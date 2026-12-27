# Erdős Problem 339 — A Short, Lean-Verified Proof by Averaging and the Optimal Exponential Rate

[C. M. Hong](https://github.com/cm-hong) · [OrchestrationAI.com](https://OrchestrationAI.com) · [ORCID](https://orcid.org/0009-0008-3012-2822)

[Paper and original Lean archive](https://doi.org/10.5281/zenodo.25666052) · [Problem 339](https://www.erdosproblems.com/339) · [Research catalogue](https://github.com/OrchestrationAI/mathematics)

## Result

For an asymptotic basis with exactly r summands, the lower density of sums of r distinct elements is at least 1/r!. For every infinite set and r ≥ 2, the limiting upper ratio of the ordinary to restricted counts is at most 2^(r−1) − Fibonacci(r−1). The r-th root of the infimum of restricted lower densities over bases of exact order r tends to 1/2.

Ordinary sums use exactly r terms with repetition. Restricted sums use exactly r distinct elements. The ratio bound assumes an infinite set and r ≥ 2. The infimum defining the exponential rate uses bases of minimal exact order.

## Formal statements and proofs

[Challenge.lean](Challenge.lean) gives the definitions and statements. Its `sorry` placeholders are the targets for comparison. [Solution.lean](Solution.lean) contains the proofs, adapted from `Erdos_339_All.lean` in the Zenodo archive by adding a module header and public imports and declarations.

[comparator.json](comparator.json) selects these declarations for checking.

- `Support339.factorial_basis`
- `Support339.theorem_four`
- `Support339.theorem_five`

## Reproduce the comparison

With Git and Elan installed, run these commands from the repository root. The project pins Lean 4.37.1 and Mathlib v4.37.1.

```sh
lake exe cache get
lake build
lake comparator
```

See [GitHub Actions](https://github.com/OrchestrationAI/erdos-339/actions) for the status of the Palomar mechanical preflight. The original audit logs are in the published archive. A successful preflight is separate from registry review and registration.

## Prior work and credits

N. Hegyvári, F. Hennecart, A. Plagne, [A proof of two Erdős conjectures on restricted addition and further results](https://doi.org/10.1515/crll.2003.055). The paper also cites [an earlier Lean formalization](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos339.lean).

C. M. Hong directed and reviewed the research. Orchestration AI, Orly AI, Anthropic and OpenAI assisted with proofs, literature searches, computation and drafting. See [formalization.yaml](formalization.yaml) for the scope and provenance of this project.

[Creative Commons Attribution 4.0 International](LICENSE)
