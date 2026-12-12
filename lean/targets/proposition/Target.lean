import Mathlib

def wishpool_target_prop : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    letI : DecidableRel G.Adj := fun _ _ => Classical.propDecidable _
    3 ≤ n ∧
      G.Connected ∧
      (∀ v : Fin n, (G.induce {u : Fin n | u ≠ v}).Connected) ∧
      (∃ (k : ℕ) (cycleVertices : Fin k → Fin n),
        4 ≤ k ∧
          Function.Injective cycleVertices ∧
          ∀ i j : Fin k,
            G.Adj (cycleVertices i) (cycleVertices j) ↔
              ((i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val)) ∧
      G.CliqueFree 5 ∧
      ∀ z : ℂ,
        Polynomial.aeval z
          (Finset.sum (Finset.range (n + 1)) (fun k =>
            Polynomial.C (↑(G.cliqueFinset k).card : ℤ) * Polynomial.X ^ k)) = 0 →
        z.im = 0
