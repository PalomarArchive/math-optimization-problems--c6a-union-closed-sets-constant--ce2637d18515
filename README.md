# A Lean Proof of the `0.38288` Bound for Union-Closed Families

We prove in Lean that the union-closed sets constant $C_6$ ([`teorth/optimizationproblems` entry `6a`](https://teorth.github.io/optimizationproblems/constants/6a.html)) satisfies $C_6 \ge 38288 / 100000 = 0.38288$ (together with the elementary upper bound $C_6 \le 1 / 2$ ensuring the supremum is well defined). The proof adapts Liu's conditionally independent coupling and Costa–Sadhu's perturbation framework without relying on Liu's two numerical hypotheses; stronger bounds and stronger Lean formalizations have been reported elsewhere.

- Proof overview, selected prior bounds, and verification instructions: [`lower-bound-lean/README.md`](lower-bound-lean/README.md)
- Main theorem: `C6a.c6a_union_closed_lower_bound` (`lower-bound-lean/Solution.lean`)
- Comparator config: [`lower-bound-lean/comparator.json`](lower-bound-lean/comparator.json)

## Building

```bash
cd lower-bound-lean
lake exe cache get
lake build Challenge Solution AxiomAudit
```

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du.

This repository is licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
