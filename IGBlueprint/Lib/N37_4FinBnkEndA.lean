import IGBlueprint.Lib.N37_4FinBnkTwB
import IGBlueprint.Lib.N37_4FinCrdChd
import IGBlueprint.Lib.N62_6FinQETrc

/-!
# Node 37.4, `EndStep`: curves along a line

`end_line_mem`: a point in the closure of the image of a line, other than `0`, is in the image. `end_join`: a join with a pause.
`end_param`: a simple curve in the closed lens which starts at the entry, does not meet the exit and is on a line that crosses the lens, runs
along the line. `end_cut`: the image of such a curve in the plane is the part of the ray between two times.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Lens
  IGBlueprint.Lib.N29_8Prop IGBlueprint.Lib.N25_6Fin

variable {f : ℝ → ℂ} {U : Window} {q : Ray} {σ r₀ r₁ : ℝ}

theorem end_arc_cont (hf : ProperLine f) : ContinuousOn (fun t => expPacked (pt (lineArc f t))) (Icc 0 1) :=
  N42_4Fin.expPacked_cont.comp (lineArc_continuousOn hf) fun t ht => by
    rcases Icc_cases ht with rfl | rfl | h
    · exact Or.inr (Or.inr lineArc_zero)
    · exact Or.inr (Or.inl lineArc_one)
    · exact Or.inl (lineArc_mem h)

/-- **A point near a line in the plane is on the line**, except for the origin. -/
theorem end_line_mem (hf : ProperLine f) {w : ℂ} (hw : w ∈ closure (range fun u => cexp (f u))) (h0 : w ≠ 0) : ∃ u, cexp (f u) = w := by
  have hK : IsClosed ((fun t => expPacked (pt (lineArc f t))) '' Icc 0 1) := (isCompact_Icc.image_of_continuousOn (end_arc_cont hf)).isClosed
  have h1 : pt w ∈ (fun t => expPacked (pt (lineArc f t))) '' Icc 0 1 := by
    refine closure_minimal ?_ hK (image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem pt hw))
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    obtain ⟨t, ht, rfl⟩ := N29_5Fin.exists_lt u
    exact ⟨t, Ioo_subset_Icc_self ht, exp_arc ht⟩
  obtain ⟨t, ht, h2⟩ := h1
  rcases Icc_cases ht with rfl | rfl | h
  · refine absurd (OnePoint.coe_injective (h2.symm.trans ?_)) h0
    beta_reduce; rw [lineArc_zero]; exact N42_4Fin.expPacked_neg
  · refine absurd (h2.symm.trans ?_) (OnePoint.coe_ne_infty w)
    beta_reduce; rw [lineArc_one]; exact N42_4Fin.expPacked_one
  · exact ⟨_, OnePoint.coe_injective ((exp_arc h).symm.trans h2)⟩

/-- **A pause at the start is invisible.** -/
theorem end_join {F : ℝ → Sph} (hF : ContinuousOn F (Icc 0 1)) : (Curve.const (F 0)).join (Curve.ofFun F) = Curve.ofFun F := by
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hF
  have hcst : ∀ t ∈ Icc (0 : ℝ) 1, (Curve.const (F 0)).run t = F 0 := fun t ht => by
    have h : (Curve.const (F 0)).run t ∈ (Curve.const (F 0)).trace := mem_image_of_mem _ ht
    rwa [DefectA06.trace_const] at h
  have h0 : (Curve.ofFun F).run 0 = F 0 := by
    have := hφ.run 0 ⟨le_rfl, zero_le_one⟩
    rwa [hφ.toClk.zero] at this
  refine Eq.trans ?_ (N62_7Fin.ofFun_run (Curve.ofFun F))
  refine N62_7Fin.ofFun_reparam (φ := fun t => max (2 * t - 1) 0) (N5_2Fin.continuousOn_run _) ?_ fun t ht => ?_
  · refine clk_of (by fun_prop) (fun x _ y _ hxy => max_le_max (by linarith) le_rfl) (by norm_num) (by norm_num)
  · split_ifs with h
    · rw [max_eq_right (by linarith), h0, hcst _ ⟨by linarith [ht.1], by linarith⟩]
    · rw [max_eq_left (by linarith)]

/-- **A curve along a line is a part of the ray.** -/
theorem end_cut (h : N28_2Fin.Fine U q) (hσ : σ ∈ Alive U q) (hf : ∀ t ≤ σ, cexp (f t) = posAt U q t) (h0 : 0 ≤ r₀)
    (h1 : r₁ ∈ Ioo (0 : ℝ) 1) (h01 : r₀ < r₁) (he : lt r₁ = σ) {ρ : ℝ → ℝ} (hc : ContinuousOn ρ (Icc 0 1)) (hm : MonotoneOn ρ (Icc 0 1))
    (hρ0 : ρ 0 = r₀) (hρ1 : ρ 1 = r₁) {F : ℝ → Sph} (hF : ∀ s ∈ Icc (0 : ℝ) 1, F s = expPacked (pt (lineArc f (ρ s)))) :
    ContinuousOn F (Icc 0 1) ∧ Curve.ofFun F = Ray.betweenCuts U q (if r₀ = 0 then none else some (lt r₀)) σ := by
  have hd : 0 < r₁ - r₀ := sub_pos.2 h01
  have key : ContinuousOn (fun x => expPacked (arcF f r₀ r₁ x)) (Icc 0 1) ∧
      (Curve.ofFun fun x => expPacked (arcF f r₀ r₁ x)) = Ray.betweenCuts U q (if r₀ = 0 then none else some (lt r₀)) σ := by
    rcases h0.eq_or_lt with h2 | h2
    · subst h2
      obtain ⟨c1, c2⟩ := head_curve h hσ hf h1 he
      exact ⟨c1, by rw [c2, ite_eq_left rfl, cut_none h hσ (head_cont h hσ)]⟩
    · have h3 : r₀ ∈ Ioo (0 : ℝ) 1 := ⟨h2, h01.trans h1.2⟩
      obtain ⟨c1, c2⟩ := mid_curve h hσ hf h3 h1 h01 he
      exact ⟨c1, by rw [c2, ite_eq_right h2.ne', cut_some h hσ (he ▸ (lt_strictMono h3 h1 h01).le)]⟩
  have hk : N62_7Fin.Clk fun s => (ρ s - r₀) / (r₁ - r₀) := by
    refine clk_of ((hc.sub continuousOn_const).div_const _) (fun x hx y hy hxy => ?_) (by simp [hρ0]) (by simp only [hρ1]; exact div_self hd.ne')
    exact div_le_div_of_nonneg_right (sub_le_sub_right (hm hx hy hxy) _) hd.le
  have hv : ∀ s ∈ Icc (0 : ℝ) 1, expPacked (arcF f r₀ r₁ ((ρ s - r₀) / (r₁ - r₀))) = F s := fun s hs => by
    rw [hF s hs]; unfold arcF
    rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
  exact ⟨(key.1.comp hk.cont hk.maps).congr fun s hs => (hv s hs).symm, (N62_7Fin.ofFun_reparam key.1 hk hv).trans key.2⟩

/-- **A simple curve in the closed lens on a line which crosses the lens.** -/
theorem end_param {l : Lens} (hv : l.valid) {b : Passage} (hb : ProperLine b.pos) (hX : l.crosses b.packedLine) {E : ℝ → Sph}
    (hE : ContinuousOn E (Icc 0 1)) (hi : InjOn E (Icc 0 1)) (hr : ∀ s ∈ Icc (0 : ℝ) 1, E s ∈ closure l.room)
    (ht : ∀ s ∈ Icc (0 : ℝ) 1, E s ∈ b.packedLine.trace) (h0 : E 0 = l.entry) (h1 : ∀ s ∈ Icc (0 : ℝ) 1, E s ≠ l.exit) :
    ∃ ρ : ℝ → ℝ, ContinuousOn ρ (Icc 0 1) ∧ StrictMonoOn ρ (Icc 0 1) ∧ 0 ≤ ρ 0 ∧ ρ 1 < 1 ∧
      ∀ s ∈ Icc (0 : ℝ) 1, E s = pt (lineArc b.pos (ρ s)) := by
  obtain ⟨hp, htr, -⟩ := hX
  obtain ⟨S, hS, hSe⟩ := packed_point hb hp.1
  obtain ⟨S', hS', hSe'⟩ := packed_point hb hp.2.1
  have hle : S ≤ S' := by rw [hSe, hSe'] at hp; exact (precedes_iff hb hS hS').1 hp
  have hlt : S < S' := lt_of_le_of_ne hle fun h => entry_ne_exit hv (by rw [hSe, hSe', h])
  have hbt := (between_eq hb hS hS' hlt).1
  rw [← hSe, ← hSe', htr] at hbt
  set c : ℝ → Sph := fun t => pt (lineArc b.pos t) with hc
  have hsub : Icc S S' ⊆ Icc 0 1 := Icc_subset_Icc hS.1 hS'.2
  have hcc : ContinuousOn c (Icc S S') := OnePoint.continuous_coe.comp_continuousOn ((lineArc_continuousOn hb).mono hsub)
  have hci : InjOn c (Icc S S') := fun x hx y hy e => lineArc_injOn hb (hsub hx) (hsub hy) (OnePoint.coe_injective e)
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, E s ∈ c '' Icc S S' := fun s hs => by
    have h2 : E s ∈ pt '' (lineArc b.pos '' Icc S S') := hbt ▸ ⟨ht s hs, hr s hs⟩
    rwa [image_image] at h2
  set g := Function.invFunOn c (Icc S S') with hg
  have hgc := N62_6Fin.cont_invFunOn isCompact_Icc hcc hci
  have q1 : ∀ s ∈ Icc (0 : ℝ) 1, g (E s) ∈ Icc S S' ∧ c (g (E s)) = E s := fun s hs =>
    ⟨Function.invFunOn_mem (hm s hs), Function.invFunOn_eq (hm s hs)⟩
  have z : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have q0 : g (E 0) = S := hci (q1 0 z).1 ⟨le_rfl, hle⟩ ((q1 0 z).2.trans (h0.trans hSe))
  have q2 : ContinuousOn (fun s => g (E s)) (Icc 0 1) := hgc.comp hE hm
  have q3 : InjOn (fun s => g (E s)) (Icc 0 1) := fun x hx y hy e => hi hx hy (by rw [← (q1 x hx).2, ← (q1 y hy).2]; exact congrArg c e)
  have q4 : StrictMonoOn (fun s => g (E s)) (Icc 0 1) := by
    rcases q2.strictMonoOn_of_injOn_Icc' zero_le_one q3 with h2 | h2
    · exact h2
    · have h3 := h2 z o one_pos
      simp only [q0] at h3
      exact absurd (q1 1 o).1.1 (not_le.2 h3)
  refine ⟨fun s => g (E s), q2, q4, hS.1.trans_eq q0.symm, ?_, fun s hs => (q1 s hs).2.symm⟩
  refine (lt_of_le_of_ne (q1 1 o).1.2 fun h2 => h1 1 o ?_).trans_le hS'.2
  rw [← (q1 1 o).2, h2]; exact hSe'.symm

end IGBlueprint.Lib.N37_4Fin
