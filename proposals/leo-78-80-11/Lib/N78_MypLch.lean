import IGBlueprint.Lib.N78_MypExt
import IGBlueprint.Lib.N11_1FinNor
import IGBlueprint.Lib.N11_1FinWord
import IGBlueprint.Lib.N14_1OpeningMatch
import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N5_4SubwindowField
import IGBlueprint.Lib.N28_2P2cLaunch
import IGBlueprint.Lib.N29_7FinArg
import IGBlueprint.Lib.N27_5FinAsmB

/-!
# Node 78.1, `SameStep`: the launch of the transition map

`bk`: the inverse of the extended edge map. `heights_tr`: if the means of the two words agree on the interval up to the turning of the derivative, then the turning vanishes there
(both words have the same weights at 0) and the heights correspond. `bl_valid`, `bl_matches`: the inverse is a launch, and it matches the identity launch of the other word.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Myp

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N37_4Fin (Edge)
open IGBlueprint.Lib.N7_1N (fw)

/-- The inverse of the extended edge map. -/
def bk (φ : ℂ → ℂ) (J : Set ℝ) (b : ℝ → ℝ) : ℂ → ℂ := Function.invFunOn (ext φ b) (Wh J)

namespace Val
variable {φ : ℂ → ℂ} {J : Set ℝ} {b : ℝ → ℝ}

theorem bk_ext (h : Val φ J b) {z : ℂ} (hz : z ∈ Wh J) : bk φ J b (ext φ b z) = z := h.inj.leftInvOn_invFunOn hz

theorem bk_real (h : Val φ J b) {x : ℝ} (hx : x ∈ J) : bk φ J b (b x : ℂ) = x := by
  rw [← ext_real φ b x]; exact h.bk_ext (Or.inr ⟨x, hx, rfl⟩)

theorem bk_up (h : Val φ J b) {z : ℂ} (hz : z ∈ H) : bk φ J b (φ z) = z := by
  rw [← h.up hz]; exact h.bk_ext (Or.inl hz)

theorem bk_cont (h : Val φ J b) {z : ℂ} (hz : z ∈ Wh J) : ContinuousWithinAt (bk φ J b) {w : ℂ | 0 ≤ w.im} (ext φ b z) := by
  unfold ContinuousWithinAt
  rw [h.bk_ext hz, Metric.tendsto_nhds]
  intro ρ hρ
  filter_upwards [mem_nhdsWithin_of_mem_nhds (h.opn hz hρ), self_mem_nhdsWithin] with w hw hi
  obtain ⟨u, hu, rfl⟩ := hw hi
  rw [h.bk_ext hu.2]; exact hu.1

theorem bk_at (h : Val φ J b) {z : ℂ} (hz : z ∈ H) : ContinuousAt (bk φ J b) (φ z) := by
  have h1 := h.bk_cont (Or.inl hz : z ∈ Wh J)
  rw [h.up hz] at h1
  exact h1.continuousAt (mem_of_superset (QuantumZipper.isOpen_H.mem_nhds (h.ed.maps hz)) fun w (hw : 0 < w.im) => hw.le)

theorem bk_deriv (h : Val φ J b) {z : ℂ} (hz : z ∈ H) : HasDerivAt (bk φ J b) (deriv φ z)⁻¹ (φ z) := by
  have hd : HasDerivAt φ (deriv φ z) (bk φ J b (φ z)) := by
    rw [h.bk_up hz]; exact (h.ed.diff.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz)).hasDerivAt
  refine HasDerivAt.of_local_left_inverse (h.bk_at hz) hd
    (QuantumZipper.CA.deriv_ne_zero_of_injOn QuantumZipper.isOpen_H h.ed.diff h.ed.inj hz) ?_
  have h1 : IsOpen (φ '' H) := QuantumZipper.CA.isOpen_image_of_injOn QuantumZipper.isOpen_H h.ed.diff h.ed.inj QuantumZipper.isOpen_H Subset.rfl
  filter_upwards [h1.mem_nhds ⟨z, hz, rfl⟩] with w hw
  obtain ⟨u, hu, rfl⟩ := hw
  rw [h.bk_up hu]

end Val

/-! ### The heights -/

theorem ev_marks (w : Word) (x : ℝ) : ∀ᶠ t in 𝓝[≠] x, t ∉ w.marks := by
  have h : (w.marks \ {x}).Finite := (N7_1H.finite_marks w).subset sdiff_subset
  filter_upwards [mem_nhdsWithin_of_mem_nhds (h.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl), self_mem_nhdsWithin] with t ht hne hm
  exact ht ⟨hm, hne⟩

namespace Val
variable {φ : ℂ → ℂ} {J : Set ℝ} {b : ℝ → ℝ}

theorem right (h : Val φ J b) {x : ℝ} (hx : x ∈ J) : Tendsto b (𝓝[>] x) (𝓝[>] (b x)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨(h.cont.continuousAt (h.ed.op.mem_nhds hx)).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (h.ed.op.mem_nhds hx)] with t ht hJ using h.mono hx hJ ht

theorem left (h : Val φ J b) {x : ℝ} (hx : x ∈ J) : Tendsto b (𝓝[<] x) (𝓝[<] (b x)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨(h.cont.continuousAt (h.ed.op.mem_nhds hx)).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (h.ed.op.mem_nhds hx)] with t ht hJ using h.mono hJ hx ht

theorem punct (h : Val φ J b) {x : ℝ} (hx : x ∈ J) : Tendsto b (𝓝[≠] x) (𝓝[≠] (b x)) := by
  rw [← nhdsLT_sup_nhdsGT, ← nhdsLT_sup_nhdsGT]
  exact (h.left hx).sup_sup (h.right hx)

/-- Off the marks the heights correspond, up to the limit `c` of the correction. -/
theorem hts (h : Val φ J b) {q : ℝ} {v w : Word} {r : ℂ → ℝ} {c x : ℝ} (hx : x ∈ J) (hr : Tendsto r (𝓝[H] (x : ℂ)) (𝓝 c))
    (hm : Tendsto (fun u => v.mean q u + r u - w.mean q (φ u)) (𝓝[H] (x : ℂ)) (𝓝 0)) (h1 : x ∉ v.marks) (h2 : b x ∉ w.marks) :
    w.heights q (b x) = v.heights q x + c := by
  have := N37_4Fin.Lfa.neBot_real x
  have a1 := (N37_3.mean_spec q v).2.2 x h1
  have a2 := ((N37_3.mean_spec q w).2.2 (b x) h2).comp (h.lim x hx)
  have a3 := ((a1.add hr).sub a2)
  linarith [tendsto_nhds_unique hm a3]

/-- **The turning vanishes on the interval, and the heights correspond.** -/
theorem turn (h : Val φ J b) (h0 : (0 : ℝ) ∈ J) (hb0 : b 0 = 0) {q : ℝ} (hq : flowing q) {v w : Word} (hv : v.ordered) (hw : w.ordered)
    (hc : ∀ s, v.cum s 0 = w.cum s 0) {ω₀ : ℂ → ℝ} (hωc : ContinuousOn ω₀ H) (hω : ∀ u ∈ H, ArgOf (ω₀ u) (deriv φ u))
    (hm : ∀ t ∈ J, Tendsto (fun u => v.mean q u + chi q * ω₀ u - w.mean q (φ u)) (𝓝[H] (t : ℂ)) (𝓝 0)) :
    (∀ t ∈ J, Tendsto ω₀ (𝓝[H] (t : ℂ)) (𝓝 0)) ∧ ∀ t ∈ J, t ∉ v.marks → b t ∉ w.marks → w.heights q (b t) = v.heights q t := by
  obtain ⟨ω, o1, o2, o3⟩ := h.ed.exists_turn ⟨0, h0⟩
  obtain ⟨j, hj⟩ := N29_7Fin.arg_const (convex_halfSpace_im_gt 0).isPreconnected hωc o1 hω o2
  have hlim : ∀ t ∈ J, Tendsto ω₀ (𝓝[H] (t : ℂ)) (𝓝 (j * (2 * π))) := fun t ht => by
    have h1 := (o3 t ht).add_const ((j : ℝ) * (2 * π))
    rw [zero_add] at h1
    exact h1.congr' (by filter_upwards [self_mem_nhdsWithin] with u hu using (hj u hu).symm)
  have hh := fun (t : ℝ) (ht : t ∈ J) => h.hts ht ((hlim t ht).const_mul (chi q)) (hm t ht)
  -- near 0 both words have the heights of the opening
  obtain ⟨δ, hδ, d1⟩ := N14_1.exists_initial_word_match hv q
  obtain ⟨δ', hδ', d2⟩ := N14_1.exists_initial_word_match hw q
  have hr := h.right h0
  rw [hb0] at hr
  have e1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ J ∧ t ∈ Ioo (-δ) δ ∧ t ∉ v.marks ∧ b t ∈ Ioo (-δ') δ' ∧ b t ∉ w.marks ∧ 0 < b t ∧ 0 < t := by
    have f1 : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun t (ht : 0 < t) => ht.ne'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (h.ed.op.mem_nhds h0), mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ), f1 (ev_marks v 0),
      hr.eventually (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (neg_lt_zero.2 hδ') hδ')), hr.eventually (f1 (ev_marks w 0)), hr.eventually self_mem_nhdsWithin,
      self_mem_nhdsWithin] with t a1 a2 a3 a4 a5 a6 a7 using ⟨a1, a2, a3, a4, a5, a6, a7⟩
  obtain ⟨t, a1, a2, a3, a4, a5, a6, a7⟩ := e1.exists
  have hz : chi q * ((j : ℝ) * (2 * π)) = 0 := by
    have b1 := hh t a1 a3 a5
    rw [(d1 t a2).2 a3, (d2 _ a4).2 a5, N6_3Nest.adj_heights, N6_3Nest.adj_heights, ite_eq_right (not_lt.2 a6.le), ite_eq_right (not_lt.2 a7.le), hc] at b1
    linarith
  have hj0 : (j : ℝ) * (2 * π) = 0 := (mul_eq_zero.1 hz).resolve_left (N27_5Fin.chi_pos hq).ne'
  refine ⟨fun t ht => hj0 ▸ hlim t ht, fun t ht k1 k2 => ?_⟩
  rw [hh t ht k1 k2, hz, add_zero]

/-- The same for the normal words. -/
theorem turn_fw (h : Val φ J b) (h0 : (0 : ℝ) ∈ J) (hb0 : b 0 = 0) {q : ℝ} (hq : flowing q) {v w : Word} (hv : v.ordered) (hw : w.ordered)
    (hc : ∀ s, v.cum s 0 = w.cum s 0) {ω₀ : ℂ → ℝ} (hωc : ContinuousOn ω₀ H) (hω : ∀ u ∈ H, ArgOf (ω₀ u) (deriv φ u))
    (hm : ∀ t ∈ J, Tendsto (fun u => v.mean q u + chi q * ω₀ u - w.mean q (φ u)) (𝓝[H] (t : ℂ)) (𝓝 0)) :
    ∀ t ∈ J, t ∉ (fw q v).marks → b t ∉ (fw q w).marks → (fw q w).heights q (b t) = (fw q v).heights q t := by
  obtain ⟨o1, c1, -⟩ := N7_1N.norm_word hq.1 hv
  obtain ⟨o2, c2, -⟩ := N7_1N.norm_word hq.1 hw
  refine (h.turn h0 hb0 hq o1 o2 (fun s => by rw [c1, c2, hc]) hωc hω fun t ht => (hm t ht).congr' ?_).2
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [N11_1FinWord.mean_congr (N11_1FinWord.heights_norm hq.1 hv) hu, N11_1FinWord.mean_congr (N11_1FinWord.heights_norm hq.1 hw) (h.ed.maps hu)]

end Val

/-! ### The launch -/

/-- The launch of the inverse. -/
def bl (φ : ℂ → ℂ) (J : Set ℝ) (b : ℝ → ℝ) (W : Word) (α : ℂ → ℝ) : Launch := ⟨W, OnePoint.map (bk φ J b), fun z => α (bk φ J b z)⟩

section Launch
variable {φ : ℂ → ℂ} {J : Set ℝ} {b : ℝ → ℝ} {N : Nest} {W : Word} {α : ℂ → ℝ}

theorem bl_pt (z : ℂ) : (bl φ J b W α).embed (pt z) = pt (bk φ J b z) := rfl

theorem inn (h : Val φ J b) (hN : N.valid) (hcl : closure (points N.outer.inside) ⊆ ext φ b '' Wh J) {z : ℂ} (hz : z ∈ points N.outer.inside) :
    ∃ u ∈ H, φ u = z := by
  obtain ⟨u, hu, rfl⟩ := hcl (subset_closure hz)
  have h1 := h.im_pos hu (N4_1.inside_le_hWin hN.2.2.1 hz)
  exact ⟨u, h1, (h.up h1).symm⟩

theorem flt (h : Val φ J b) (hN : N.valid) (hcl : closure (points N.outer.inside) ⊆ ext φ b '' Wh J) {x : ℝ} (hx : x ∈ N.outer.flat) : ∃ t ∈ J, b t = x := by
  obtain ⟨u, hu | ⟨t, ht, rfl⟩, e⟩ := hcl (N28_2P2.flat_mem_closure hN.2.2.1 hx)
  · rw [h.up hu] at e; exact absurd (e ▸ h.ed.maps hu) real_ne
  · rw [ext_real] at e; exact ⟨t, ht, Complex.ofReal_injective e⟩

theorem bl_wall (h : Val φ J b) {t : ℝ} (ht : t ∈ J) : (bl φ J b W α).wall (b t) = t := by
  show (bk φ J b (b t : ℂ)).re = t
  rw [h.bk_real ht, Complex.ofReal_re]

/-- **The launch is valid.** -/
theorem bl_valid (h : Val φ J b) (h0 : (0 : ℝ) ∈ J) (hb0 : b 0 = 0) (hN : N.valid) (hcl : closure (points N.outer.inside) ⊆ ext φ b '' Wh J) (hW : W.ready)
    (hαc : ContinuousOn α H) (hα : ∀ u ∈ H, ArgOf (α u) (deriv φ u)⁻¹) : (bl φ J b W α).valid N := by
  have hO := hN.2.2.1
  have hcp : ∀ p ∈ closure (onSphere N.outer.inside), ∃ u ∈ Wh J, p = pt (ext φ b u) := fun p hp => by
    obtain ⟨h1, h2⟩ := N28_2P2.mem_closure_points hO hp
    obtain ⟨u, hu, e⟩ := hcl h2
    exact ⟨u, hu, by rw [e, h1]⟩
  have hbU : MapsTo (bk φ J b) (points N.outer.inside) H := fun z hz => by
    obtain ⟨u, hu, rfl⟩ := inn h hN hcl hz; rwa [h.bk_up hu]
  refine ⟨hW, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · have h1 := h.bk_real h0
    rw [hb0, Complex.ofReal_zero] at h1
    show pt (bk φ J b 0) = pt 0; rw [h1]
  · intro p hp
    obtain ⟨u, hu, rfl⟩ := hcp p hp
    have h1 : Tendsto (fun z => pt (bk φ J b z)) (𝓝[{w : ℂ | 0 ≤ w.im}] (ext φ b u)) (𝓝 (pt (bk φ J b (ext φ b u)))) :=
      (OnePoint.continuous_coe.tendsto _).comp (h.bk_cont hu)
    show Tendsto _ (𝓝[closure (onSphere N.outer.inside)] (pt (ext φ b u))) (𝓝 (pt (bk φ J b (ext φ b u))))
    refine Tendsto.mono_left (x := 𝓝[pt '' {w : ℂ | 0 ≤ w.im}] (pt (ext φ b u))) ?_ (nhdsWithin_mono _ fun p hp => ?_)
    · have e := OnePoint.isOpenEmbedding_coe.isEmbedding.map_nhdsWithin_eq {w : ℂ | 0 ≤ w.im} (ext φ b u)
      show Tendsto _ (𝓝[((↑) : ℂ → OnePoint ℂ) '' {w : ℂ | 0 ≤ w.im}] ((ext φ b u : ℂ) : OnePoint ℂ)) _
      rw [← e, tendsto_map'_iff]; exact h1
    · obtain ⟨u', hu', rfl⟩ := hcp p hp; exact ⟨_, h.im hu', rfl⟩
  · intro p hp p' hp' he
    obtain ⟨u, hu, rfl⟩ := hcp p hp
    obtain ⟨u', hu', rfl⟩ := hcp p' hp'
    rw [bl_pt, bl_pt, h.bk_ext hu, h.bk_ext hu'] at he
    rw [OnePoint.coe_injective he]
  · rintro _ ⟨z, hz, rfl⟩; exact ⟨_, hbU hz, rfl⟩
  · rintro ⟨p, hp, he⟩
    obtain ⟨u, hu, rfl⟩ := hcp p hp
    exact OnePoint.coe_ne_infty _ he
  · intro z hz
    obtain ⟨u, hu, rfl⟩ := inn h hN hcl hz
    exact (h.bk_deriv hu).differentiableAt.differentiableWithinAt
  · intro z hz
    obtain ⟨u, hu, rfl⟩ := inn h hN hcl hz
    have h1 : ContinuousAt α (bk φ J b (φ u)) := by rw [h.bk_up hu]; exact hαc.continuousAt (QuantumZipper.isOpen_H.mem_nhds hu)
    exact (ContinuousAt.comp (f := bk φ J b) h1 (h.bk_at hu)).continuousWithinAt
  · intro z hz
    obtain ⟨u, hu, rfl⟩ := inn h hN hcl hz
    show ArgOf (α (bk φ J b (φ u))) (deriv (bk φ J b) (φ u))
    rw [(h.bk_deriv hu).deriv, h.bk_up hu]; exact hα u hu
  · intro x hx x' hx' hlt
    obtain ⟨t, ht, rfl⟩ := flt h hN hcl hx
    obtain ⟨t', ht', rfl⟩ := flt h hN hcl hx'
    rw [bl_wall h ht, bl_wall h ht']; exact (h.mono.lt_iff_lt ht ht').1 hlt
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := flt h hN hcl hx
    rw [bl_wall h ht]
    show pt (bk φ J b (b t : ℂ)) = pt t
    rw [h.bk_real ht]

/-- **The launch matches the identity launch.** -/
theorem bl_matches (h : Val φ J b) (h0 : (0 : ℝ) ∈ J) (hb0 : b 0 = 0) (hN : N.valid) (hcl : closure (points N.outer.inside) ⊆ ext φ b '' Wh J) {q : ℝ} (hq : 0 < q)
    {v w : Word} (hv : v.ordered) (hw : w.ordered) (hα : ∀ t ∈ J, Tendsto α (𝓝[H] (t : ℂ)) (𝓝 0))
    (h1 : ∀ t ∈ J, t ∉ v.marks → b t ∉ w.marks → w.heights q (b t) = v.heights q t)
    (h2 : ∀ t ∈ J, t ∉ (fw q v).marks → b t ∉ (fw q w).marks → (fw q w).heights q (b t) = (fw q v).heights q t) :
    (N37_3.idLaunch (fw q w)).matchesOn N q (bl φ J b (fw q v) α) := by
  intro x hx
  obtain ⟨t, ht, rfl⟩ := flt h hN hcl (Ioo_subset_Icc_self hx)
  have hA : (N37_3.idLaunch (fw q w)).wall (b t) = b t := rfl
  rw [hA, bl_wall h ht]
  have hmk : b t ∈ (fw q w).marks ↔ t ∈ (fw q v).marks := by
    by_cases ht0 : t = 0
    · subst ht0; rw [hb0]; exact iff_of_true (N11_1FinWord.zero_mem_marks _) (N11_1FinWord.zero_mem_marks _)
    · have hbt : b t ≠ 0 := fun e => ht0 (h.mono.injOn ht h0 (e.trans hb0.symm))
      refine (N11_1FinWord.marks_congr hq hv hw (h.right ht) (h.left ht) ?_ ht0 hbt).symm
      filter_upwards [mem_nhdsWithin_of_mem_nhds (h.ed.op.mem_nhds ht), ev_marks v t, (h.punct ht).eventually (ev_marks w (b t))] with y a1 a2 a3
        using (h1 y a1 a2 a3).symm
  refine ⟨hmk, ⟨0, tendsto_const_nhds, ?_⟩, fun hn => h2 t ht (fun h => hn (hmk.2 h)) hn⟩
  have h3 := h.bk_cont (Or.inr ⟨t, ht, rfl⟩ : (t : ℂ) ∈ Wh J)
  unfold ContinuousWithinAt at h3
  rw [ext_real, h.bk_real ht] at h3
  refine (hα t ht).comp (tendsto_nhdsWithin_iff.2 ⟨h3.mono_left (nhdsWithin_mono _ fun z hz => ?_), ?_⟩)
  · exact (show 0 < z.im from N4_1.inside_le_hWin hN.2.2.1 hz).le
  · filter_upwards [self_mem_nhdsWithin] with z hz
    obtain ⟨u, hu, rfl⟩ := inn h hN hcl hz; rwa [h.bk_up hu]

/-- **The field which the launch reads.** -/
theorem bl_field (h : Val φ J b) (hN : N.valid) (hcl : closure (points N.outer.inside) ⊆ ext φ b '' Wh J) {q : ℝ} {F F₁ : ℂ → ℂ} {a a₁ : ℂ → ℝ}
    (hF : DifferentiableOn ℂ F H) (hFi : InjOn F H) (hFm : MapsTo F H H) (ha : Lift H F a)
    (hF₁ : DifferentiableOn ℂ F₁ H) (hFi₁ : InjOn F₁ H) (hFm₁ : MapsTo F₁ H H) (ha₁ : Lift H F₁ a₁) (hαc : ContinuousOn α H)
    (he : ∀ u ∈ H, F₁ (φ u) = F u) (hα : ∀ u ∈ H, a u + α u = a₁ (φ u)) (g : HField) :
    (bl φ J b W α).localField N q (coordField hWin F a (chi q) g) = restrictField N.middle.inside (coordField hWin F₁ a₁ (chi q) g) := by
  have hMO : points N.middle.inside ⊆ points N.outer.inside := fun z hz => by
    obtain ⟨z', hz', e⟩ := hN.2.2.2.2.2.2.1 ⟨z, hz, rfl⟩
    rwa [← OnePoint.coe_injective e]
  have hw := fun z (hz : z ∈ points N.middle.inside) => inn h hN hcl (hMO hz)
  have hPW : points hWin = H := rfl
  rw [N5_4.restrict_coordField (N4_1.inside_le_hWin hN.2.1) (hPW ▸ hF₁) (hPW ▸ hFi₁) (by rw [hPW]; exact hFm₁) (hPW ▸ ha₁)]
  refine N14_1.coordField_comp_on (V := hWin) (chi q) (hPW ▸ hF) (hPW ▸ hFi) (by rw [hPW]; exact hFm) (hPW ▸ ha.1) ?_ ?_ ?_ ?_ ?_ ?_ g
  · intro z hz
    obtain ⟨u, hu, rfl⟩ := hw z hz
    exact (h.bk_deriv hu).differentiableAt.differentiableWithinAt
  · intro z hz z' hz' e
    obtain ⟨u, hu, rfl⟩ := hw z hz
    obtain ⟨u', hu', rfl⟩ := hw z' hz'
    have e : bk φ J b (φ u) = bk φ J b (φ u') := e
    rw [h.bk_up hu, h.bk_up hu'] at e; rw [e]
  · intro z hz
    obtain ⟨u, hu, rfl⟩ := hw z hz
    show bk φ J b (φ u) ∈ points hWin
    rw [hPW, h.bk_up hu]; exact hu
  · intro z hz
    obtain ⟨u, hu, rfl⟩ := hw z hz
    have h1 : ContinuousAt α (bk φ J b (φ u)) := by rw [h.bk_up hu]; exact hαc.continuousAt (QuantumZipper.isOpen_H.mem_nhds hu)
    exact (ContinuousAt.comp (f := bk φ J b) h1 (h.bk_at hu)).continuousWithinAt
  · intro z hz
    obtain ⟨u, hu, rfl⟩ := hw z hz
    show F (bk φ J b (φ u)) = F₁ (φ u)
    rw [h.bk_up hu, he u hu]
  · intro z hz
    obtain ⟨u, hu, rfl⟩ := hw z hz
    show a (bk φ J b (φ u)) + α (bk φ J b (φ u)) = a₁ (φ u)
    rw [h.bk_up hu, hα u hu]

end Launch
end IGBlueprint.Lib.N78_Myp
