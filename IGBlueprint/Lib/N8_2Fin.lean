import IGBlueprint.Lib.N8_2FinTop

/-!
# Node 8.2: changing the top displacement

`n8_2_of`: node 8.2 from the frozen statement of node 7.3 (used only for `Base`: the two passes end with
chords and their fields are fresh). The truncated values of the double pass along `u` are at most the lower
limit of those along `u.changeTop (b j)`, with one more piece in each pass (`top_low`). In the first pass
the new mark is remote: the pieces before it are coupled (`far_coupling`), and the last piece, from the
remote mark to infinity, does not come back (`far_end`), so that the retained charts and the remaining walls
converge up to a first step of the second pass at a point that tends to the root (`end_conv`). In the second
pass the mark at this step merges with the root (`est_axis`, `pay_axis`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_2Fin

open IGBlueprint

/-- **Node 8.2**, changing the top displacement, from node 7.3. -/
theorem n8_2_of
    (h73 : ∀ (k : ℝ) (s : Side) (u : Wall), ordinary k → u.valid →
      let P := (passWord k s u).field k
      let A := upPass k s u
      Sampler sampleStage ∧ IsProbabilityMeasure P ∧
      (∀ᵐ h ∂P, (A h).good ∧ (A h).down.good ∧
        (∀ x : ℝ, 0 ≤ x → (A h).down.remaining.val x = 0)) ∧
      Pass.fresh P k (fun _ => ()) A ∧
      Pass.fresh P k (fun h => (A h).endHistory) (fun h => (A h).down) ∧
      ∀ M, Middle M →
        IsProbabilityMeasure (bufferedWalks k s u M) ∧
        (∀ᵐ W ∂bufferedWalks k s u M, SafeWalks s M W))
    (k : ℝ) (hk : ordinary k) (M : Curve) (hm : Middle M)
    (u : Wall) (hu : u.valid) (h : u.top < 0) (b : ℕ → ℝ)
    (hc : ∀ n, 0 < b n ∧ ∀ i, u.pos i < b n) (hb : Tendsto b atTop atTop) :
    u.shieldLimit (fun n => u.changeTop (b n)) k .left M := by
  refine shield_top (fun _ _ hv => N8_1Fin.base_of h73 hk hv) hk hm hu h
    (fun n => ⟨(hc n).1, fun m hm' => ?_⟩) hb
  obtain ⟨i, rfl⟩ := List.get_of_mem hm'
  exact (hc n).2 i

end IGBlueprint.Lib.N8_2Fin
