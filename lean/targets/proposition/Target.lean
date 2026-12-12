import Mathlib

def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    let isPositive := fun {ι : Type} [Fintype ι] (R : Matrix ι ι ℂ) =>
      R.IsHermitian ∧ ∀ v : ι → ℂ,
        0 ≤ (Finset.univ.sum (fun i =>
          Finset.univ.sum (fun j => star (v i) * R i j * v j))).re
    let isDensity := fun {ι : Type} [Fintype ι] (R : Matrix ι ι ℂ) =>
      isPositive R ∧ Matrix.trace R = 1
    let partialTraceB := fun (R : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) =>
      (fun i k => Finset.univ.sum (fun j : Fin d => R (i, j) (k, j)) :
        Matrix (Fin d) (Fin d) ℂ)
    let partialTraceA := fun (R : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) =>
      (fun j l => Finset.univ.sum (fun i : Fin d => R (i, j) (i, l)) :
        Matrix (Fin d) (Fin d) ℂ)
    let partialTransposeB := fun (R : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) =>
      (fun x y => R (x.1, y.2) (y.1, x.2) :
        Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    let traceNorm := fun (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) =>
      sSup {r : ℝ | ∃ U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
        U.conjTranspose * U = 1 ∧ r = (Matrix.trace (U * M)).re}
    let negativity := fun (R : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) =>
      (traceNorm (partialTransposeB R) - 1) / 2
    let isFilter := fun (F : Matrix (Fin d) (Fin d) ℂ) =>
      isPositive (1 - F.conjTranspose * F)
    let filterProduct := fun (A B : Matrix (Fin d) (Fin d) ℂ) =>
      (fun x y => A x.1 y.1 * B x.2 y.2 :
        Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    let singlet : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := fun x y =>
      if x.1 = x.2 ∧ y.1 = y.2 then 1 / (d : ℂ) else 0
    ∀ marginalA marginalB : Matrix (Fin d) (Fin d) ℂ,
      isDensity marginalA → isDensity marginalB →
      let feasible := fun (R : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) =>
        isDensity R ∧ partialTraceB R = marginalA ∧ partialTraceA R = marginalB
      ∀ ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
        feasible ρ → (∀ σ, feasible σ → negativity σ ≤ negativity ρ) →
        ∃ A B : ℕ → Matrix (Fin d) (Fin d) ℂ,
          let filtered := fun n =>
            let K : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := filterProduct (A n) (B n)
            K * ρ * K.conjTranspose
          let probability := fun n => (Matrix.trace (filtered n)).re
          (∀ n, isFilter (A n) ∧ isFilter (B n) ∧ 0 < probability n) ∧
          Filter.Tendsto probability Filter.atTop (nhds (0 : ℝ)) ∧
          ∀ i j, Filter.Tendsto (fun n => filtered n i j / (probability n : ℂ))
            Filter.atTop (nhds (singlet i j))
