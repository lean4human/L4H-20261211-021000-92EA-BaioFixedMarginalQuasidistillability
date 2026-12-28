import Target
import Marginals92

open Marginals

/-- The frozen problem permits a pure marginal. With the other marginal
maximally mixed the unique joint state is mixed and remains a product
after local filtering. This does not address full-rank marginals. -/
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  specialize h 2 (by decide)
  dsimp only at h
  have maximizes : ∀ σ : Joint, (density σ ∧ fstMarg σ = α ∧ sndMarg σ = β) → σ = rho := by
    rintro σ ⟨hd,h1,h2⟩
    exact Marginals.unique hd h1 h2
  obtain ⟨A,B,hAB⟩ := h α β density_α density_β rho ⟨density_rho,rho_fst,rho_snd⟩
    (fun σ hs => by rw [maximizes σ hs])
  let p (n : ℕ) := (((result (A n) (B n)).trace.re : ℝ) : ℂ)
  apply impossible A B p
  intro i j
  have ht := hAB.2.2 (i,j) (i,j)
  simp only [and_self, Nat.cast_ofNat] at ht
  exact ht
