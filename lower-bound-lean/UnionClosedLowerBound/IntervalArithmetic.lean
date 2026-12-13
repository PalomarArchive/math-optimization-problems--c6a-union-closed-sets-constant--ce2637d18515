module


@[expose] public section

namespace C6a

def SCALE : Nat := 100000000000000

def LN2_LO : Int := 69314718055994

def LN2_HI : Int := 69314718055995

def TR_NUM : Nat := 20255713
def TR_DEN : Nat := 20256250

def S_MIN_DEN : Nat := 4096

def natCdiv (a b : Nat) : Nat := (a + b - 1) / b

def intCdivPos (a : Int) (b : Nat) : Int :=
  if a ≥ 0 then
    Int.ofNat (natCdiv a.toNat b)
  else
    -(Int.ofNat ((-a).toNat / b))

def reduceLog : Nat → Nat → Nat → Int → Nat × Nat × Int
  | 0, num, den, k => (num, den, k)
  | fuel + 1, num, den, k =>
      if 3 * num < 2 * den then
        reduceLog fuel (2 * num) den (k - 1)
      else if 3 * num > 4 * den then
        reduceLog fuel num (2 * den) (k + 1)
      else
        (num, den, k)

def atanhLoop : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, _, _, _, _, sumLo, sumHi => (sumLo, sumHi)
  | steps + 1, m, a2, b2, tLo, tHi, sumLo, sumHi =>
      let tLo' := (tLo * a2) / b2
      let tHi' := natCdiv (tHi * a2) b2
      let d := 2 * m + 1
      atanhLoop steps (m + 1) a2 b2 tLo' tHi' (sumLo + tLo' / d) (sumHi + natCdiv tHi' d)

def logBoundsNat (p q : Nat) : Option (Int × Int) :=
  if p == 0 || q == 0 then none
  else
    let (num, den, k) := reduceLog 64 p q 0
    if 2 * den ≤ 3 * num && 3 * num ≤ 4 * den then
      let neg := num < den
      let a := if neg then den - num else num - den
      let b := num + den
      let tLo0 := (SCALE * a) / b
      let tHi0 := natCdiv (SCALE * a) b
      let (sumLo, sumHi) := atanhLoop 7 1 (a * a) (b * b) tLo0 tHi0 tLo0 tHi0
      let uLo : Int := Int.ofNat (2 * sumLo)
      let uHi : Int := Int.ofNat (2 * sumHi + 20)
      let (lyLo, lyHi) := if neg then (-uHi, -uLo) else (uLo, uHi)
      if k ≥ 0 then
        some (lyLo + k * LN2_LO, lyHi + k * LN2_HI)
      else
        some (lyLo + k * LN2_HI, lyHi + k * LN2_LO)
    else none

def binEntBoundsNat (p q : Nat) : Option (Nat × Nat) :=
  if p == 0 || p ≥ q then none
  else
    match logBoundsNat q p, logBoundsNat q (q - p) with
    | some (l1Lo, l1Hi), some (l2Lo, l2Hi) =>
        if l1Lo ≥ 0 && l2Lo ≥ 0 && l1Hi ≥ 0 && l2Hi ≥ 0 then
          let lo := (p * l1Lo.toNat) / q + ((q - p) * l2Lo.toNat) / q
          let hi := natCdiv (p * l1Hi.toNat) q + natCdiv ((q - p) * l2Hi.toNat) q
          some (lo, hi)
        else none
    | _, _ => none

def hpBoundsNat (p q : Nat) : Option (Int × Int) :=
  if p == 0 || p ≥ q then none
  else logBoundsNat (q - p) p

def q70Frac (p q : Nat) : Nat × Nat :=
  let om := q - p
  (om * om * (100 * q * q + 49 * p * p), 100 * q * q * q * q)

def checkU2Witness (p q v : Nat) : Bool :=
  let (num, den) := q70Frac p q
  match binEntBoundsNat num den with
  | some (hqLo, _) => decide (v * v ≤ SCALE * hqLo)
  | none => false

def checkCorner (sd td uLoN uHiN du hUloLo hUhiLo sn tn vs vt hsUb htUb : Nat) : Bool :=
  let aSNum := TR_NUM * sd - TR_DEN * sn
  let aTNum := TR_NUM * td - TR_DEN * tn
  let uN := (sd - sn) * (td - tn)
  let k1Lb := ((uHiN - uN) * hUloLo + (uN - uLoN) * hUhiLo) / du
  let u2Lb := (vs * vt) / SCALE
  let lhs := 811 * k1Lb + 189 * u2Lb
  let rhs := natCdiv (aTNum * hsUb) (25000 * td) + natCdiv (aSNum * htUb) (25000 * sd)
  decide (rhs ≤ lhs)

def checkLeaf (s0n s1n sd t0n t1n td vs0 vs1 vt0 vt1 : Nat) : Bool :=
  if !(0 < s0n && s0n < s1n && s1n ≤ sd && 0 < t0n && t0n < t1n && t1n ≤ td) then false
  else if TR_DEN * t1n > TR_NUM * td || TR_DEN * s1n > TR_NUM * sd then false
  else if !(checkU2Witness s0n sd vs0 && checkU2Witness s1n sd vs1 &&
            checkU2Witness t0n td vt0 && checkU2Witness t1n td vt1) then false
  else
    let uLoN := (sd - s1n) * (td - t1n)
    let uHiN := (sd - s0n) * (td - t0n)
    let ud := sd * td
    if !(0 < uLoN && uLoN < uHiN && uHiN < ud) then false
    else
      match binEntBoundsNat uLoN ud, binEntBoundsNat uHiN ud,
            binEntBoundsNat (s0n + s1n) (2 * sd), binEntBoundsNat (t0n + t1n) (2 * td),
            hpBoundsNat (s0n + s1n) (2 * sd), hpBoundsNat (t0n + t1n) (2 * td) with
      | some (hUloLo, _), some (hUhiLo, _),
        some (_, hSmHi), some (_, hTmHi),
        some (gsLo, gsHi), some (gtLo, gtHi) =>
          let du := uHiN - uLoN
          let gsMid : Int := (gsLo + gsHi) / 2
          let gsErr : Int := intCdivPos (gsHi - gsLo + 1) 2
          let gtMid : Int := (gtLo + gtHi) / 2
          let gtErr : Int := intCdivPos (gtHi - gtLo + 1) 2
          let dsN : Int := Int.ofNat (s1n - s0n)
          let dtN : Int := Int.ofNat (t1n - t0n)
          let hsUb0I : Int := Int.ofNat hSmHi + intCdivPos ((gsErr - gsMid) * dsN) (2 * sd)
          let hsUb1I : Int := Int.ofNat hSmHi + intCdivPos ((gsErr + gsMid) * dsN) (2 * sd)
          let htUb0I : Int := Int.ofNat hTmHi + intCdivPos ((gtErr - gtMid) * dtN) (2 * td)
          let htUb1I : Int := Int.ofNat hTmHi + intCdivPos ((gtErr + gtMid) * dtN) (2 * td)
          if !(hsUb0I ≥ 0 && hsUb1I ≥ 0 && htUb0I ≥ 0 && htUb1I ≥ 0) then false
          else
            let hs0 := hsUb0I.toNat
            let hs1 := hsUb1I.toNat
            let ht0 := htUb0I.toNat
            let ht1 := htUb1I.toNat
            checkCorner sd td uLoN uHiN du hUloLo hUhiLo s0n t0n vs0 vt0 hs0 ht0 &&
            checkCorner sd td uLoN uHiN du hUloLo hUhiLo s0n t1n vs0 vt1 hs0 ht1 &&
            checkCorner sd td uLoN uHiN du hUloLo hUhiLo s1n t0n vs1 vt0 hs1 ht0 &&
            checkCorner sd td uLoN uHiN du hUloLo hUhiLo s1n t1n vs1 vt1 hs1 ht1
      | _, _, _, _, _, _ => false

structure RectTile where
  s0n : Nat
  s1n : Nat
  sd  : Nat
  t0n : Nat
  t1n : Nat
  td  : Nat
  vs0 : Nat
  vs1 : Nat
  vt0 : Nat
  vt1 : Nat

def RectTile.valid (b : RectTile) : Bool :=
  checkLeaf b.s0n b.s1n b.sd b.t0n b.t1n b.td b.vs0 b.vs1 b.vt0 b.vt1

structure VerticalStrip where
  x0n  : Nat
  x1n  : Nat
  xd   : Nat
  refs : List (Nat × Nat)

def checkStripChain (lookup : Nat → Nat → Option RectTile)
    (x0n x1n xd : Nat) : Nat → Nat → List (Nat × Nat) → Bool
  | cn, cd, [] => decide (TR_NUM * cd ≤ cn * TR_DEN)
  | cn, cd, (pg, idx) :: rest =>
      match lookup pg idx with
      | none => false
      | some b =>
          decide (0 < b.sd ∧ 0 < b.td ∧
                  b.s0n * xd ≤ x0n * b.sd ∧ x1n * b.sd ≤ b.s1n * xd ∧
                  b.t0n * cd ≤ cn * b.td) &&
          checkStripChain lookup x0n x1n xd b.t1n b.td rest

def checkStripPartition (lookup : Nat → Nat → Option RectTile) :
    Nat → Nat → List VerticalStrip → Bool
  | cn, cd, [] => decide (TR_NUM * cd ≤ cn * TR_DEN)
  | cn, cd, st :: rest =>
      decide (0 < st.xd ∧ st.x0n * cd ≤ cn * st.xd) &&
      checkStripChain lookup st.x0n st.x1n st.xd st.x0n st.xd st.refs &&
      checkStripPartition lookup st.x1n st.xd rest

end C6a
