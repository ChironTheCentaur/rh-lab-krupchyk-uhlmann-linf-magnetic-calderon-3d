# Krupchyk–Uhlmann 3D `L^∞` Magnetic Schrödinger Calderón Uniqueness (Lean 4.36.0)

Standalone, axiom-clean Lean 4.36.0 + Mathlib formalization of **Krupchyk–Uhlmann (2014)**, *Uniqueness in an Inverse Boundary Problem for a Magnetic Schrödinger Operator with a Bounded Magnetic Potential*, *Comm. Math. Phys.* 327(3), 993–1009 (`doi:10.1007/s00220-014-1942-z`, `arXiv:1206.4727`), Theorem 1.1 in dimension 3 (in exterior Cauchy-data form):

1. **`krupchyk_uhlmann_linf_magnetic_calderon_uniqueness_3d`**: For complex `L^∞` magnetic potentials `A₁, A₂ : Fin 3 → R3 → ℂ` and electric potentials `q₁, q₂ : R3 → ℂ` supported a.e. in `closedBall 0 R`, and any `R' > R`: if every weak `H¹` solution of `L_{A₁,q₁} u = ∑ⱼ (Dⱼ + A₁ⱼ)² u + q₁ u = 0` on `ball 0 R'` agrees a.e. on the exterior shell `ball 0 R' \ closedBall 0 R` with a weak `H¹` solution for `(A₂, q₂)` (one-way exterior Cauchy-data inclusion), then `curl A₁ = curl A₂` as distributions on `ℝ³` and `q₁ = q₂` a.e. — with **no smallness**, **no regularity beyond `L^∞`**, and **no Dirichlet-eigenvalue hypothesis**.
2. **`smooth_gauge_invariance_exterior_data_3d`**: Exact two-sided invariance of weak `H¹` solutions (`u ↦ e^{-iψ} u`) and exterior Cauchy data under smooth compactly supported gauge transformations `A ↦ A + ∇ψ` (`tsupport ψ ⊆ closedBall 0 R`).
3. **`concrete_nontrivial_gauge_pair_witness_3d`**: Explicit non-vacuous witness (`A₁ = 0`, `A₂ = ∇ψ` for a smooth radial cutoff `ψ`, `q = 0`, and a weak solution `u₂ = e^{-iψ}` of `L_{A₂,q} u₂ = 0` on `ball 0 R'` that is not a.e. zero on `ball 0 R'`, stated in Lean as `¬ (u₂ =ᵐ[volume.restrict (ball 0 R')] 0)`) certifying both non-vacuity of `IsMagSol`/`ExteriorMagDataSubset` and sharpness of curl-only recovery.

> **Scope note:** The theorem is formalized in exterior Cauchy-data form on concentric balls `closedBall 0 R ⊂ ball 0 R'`. The standard reduction from Cauchy data sets on an arbitrary bounded open set `Ω` with `closedBall 0 R ⊆ Ω ⊆ ball 0 R'` to this exterior form is not formalized.

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```
