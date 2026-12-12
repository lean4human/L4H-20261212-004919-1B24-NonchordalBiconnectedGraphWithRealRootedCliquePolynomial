import Target

private def fourCycle : SimpleGraph (Fin 4) := SimpleGraph.cycleGraph 4

private instance fourCycleDecidableAdj : DecidableRel fourCycle.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.cycleGraph 4).Adj)

private theorem fourCycle_afterDeletion_connected (v : Fin 4) :
    (fourCycle.induce {u : Fin 4 | u ≠ v}).Connected := by
  have shortWalk (removed a b : Fin 4) : a ≠ removed → b ≠ removed →
      a = b ∨ fourCycle.Adj a b ∨
        ∃ w : Fin 4, w ≠ removed ∧ fourCycle.Adj a w ∧ fourCycle.Adj w b := by
    fin_cases removed <;> fin_cases a <;> fin_cases b <;> decide
  have hexists (r : Fin 4) : ∃ u : Fin 4, u ≠ r := by fin_cases r <;> decide
  obtain ⟨u, hu⟩ := hexists v
  let : Nonempty {u : Fin 4 | u ≠ v} := ⟨⟨u, hu⟩⟩
  refine SimpleGraph.Connected.mk ?_
  intro a b
  rcases shortWalk v a.val b.val a.property b.property with h | hh | ⟨w, hw, haw, hwb⟩
  · have he : a = b := Subtype.ext h
    subst b
    exact ⟨.nil⟩
  · exact ⟨.cons hh .nil⟩
  · have first : (fourCycle.induce {u : Fin 4 | u ≠ v}).Adj a ⟨w, hw⟩ := haw
    have second : (fourCycle.induce {u : Fin 4 | u ≠ v}).Adj ⟨w, hw⟩ b := hwb
    exact ⟨.cons first (.cons second .nil)⟩

private theorem fourCycle_around (i j : Fin 4) :
    fourCycle.Adj i j ↔ (i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val := by
  fin_cases i <;> fin_cases j <;> decide

private theorem fourCycle_eval [inst : DecidableRel fourCycle.Adj] (z : ℂ) :
    Polynomial.aeval z (Finset.sum (Finset.range 5) (fun k =>
      Polynomial.C (↑(fourCycle.cliqueFinset k).card : ℤ) * Polynomial.X ^ k))
      = (1 + 2 * z) ^ 2 := by
  have heq : inst = fourCycleDecidableAdj := by
    funext a b
    exact Subsingleton.elim _ _
  subst inst
  have hzero : (fourCycle.cliqueFinset 0).card = 1 := by decide
  have hone : (fourCycle.cliqueFinset 1).card = 4 := by decide
  have htwo : (fourCycle.cliqueFinset 2).card = 4 := by decide
  have hthree : (fourCycle.cliqueFinset 3).card = 0 := by decide
  have hfour : (fourCycle.cliqueFinset 4).card = 0 := by decide
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    hzero, hone, htwo, hthree, hfour]
  simp [map_ofNat]
  ring

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨4, fourCycle, by decide, SimpleGraph.connected_cycleGraph_add_one,
    fourCycle_afterDeletion_connected, ⟨4, id, by decide, fun _ _ h => h, fourCycle_around⟩,
    SimpleGraph.cliqueFree_of_card_lt (by decide), ?_⟩
  intro z hz
  have hzpow := (@fourCycle_eval (fun _ _ => Classical.propDecidable _) z).symm.trans hz
  have hz' : 1 + 2 * z = 0 := by simpa using hzpow
  have him := congrArg Complex.im hz'
  change 0 + (2 * z).im = 0 at him
  simp [Complex.mul_im] at him
  linarith
