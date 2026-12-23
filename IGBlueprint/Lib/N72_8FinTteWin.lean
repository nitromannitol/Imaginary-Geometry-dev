import IGBlueprint.Lib.N72_8FinTtePsi
import IGBlueprint.Lib.N72_8FinTteMon
import IGBlueprint.Lib.N72_8FinTteCnt
import IGBlueprint.Lib.N4_5
import IGBlueprint.Lib.N27_4FinRecover

/-!
# Node 72.8, `TubeExists`: the window and the end

`exists_win`: a bounded window which has all points of the half-plane near a compact set and meets the line in `J` only. `tubeOne`, `tubeExists`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_8Fin.Tsn

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_8Fin

namespace Tte

/-- **The window.** -/
theorem exists_win {J : Set ℝ} (hJ : IsOpen J) (hJn : (Jᶜ).Nonempty) {Y : Set ℂ} (hY : IsCompact Y) (hYP : Y ⊆ Pc) (hYJ : ∀ x : ℝ, (x : ℂ) ∈ Y → x ∈ J) :
    ∃ V O : Set ℂ, IsOpen V ∧ IsConnected V ∧ V ⊆ H ∧ IsCompact (closure V) ∧ (∀ x : ℝ, (x : ℂ) ∈ closure V → x ∈ J) ∧ IsOpen O ∧ Y ⊆ O ∧ H ∩ O ⊆ V := by
  let f : ℂ → ℝ := fun z => z.im + infDist z.re Jᶜ
  have hdc : Continuous fun z : ℂ => infDist z.re Jᶜ := (continuous_infDist_pt _).comp Complex.continuous_re
  have hf : Continuous f := Complex.continuous_im.add hdc
  have hf0 : ∀ z ∈ Y, 0 < f z := fun z hz => by
    have h1 : 0 ≤ z.im := hYP hz
    have h2 := infDist_nonneg (x := z.re) (s := Jᶜ)
    rcases eq_or_lt_of_le h1 with h | h
    · have h3 : z.re ∈ J := hYJ _ (by rwa [show ((z.re : ℝ) : ℂ) = z from Complex.ext (by simp) (by simpa using h)])
      have h4 := (hJ.isClosed_compl.notMem_iff_infDist_pos hJn).1 (fun h5 : z.re ∈ Jᶜ => h5 h3)
      show 0 < z.im + infDist z.re Jᶜ; linarith
    · show 0 < z.im + infDist z.re Jᶜ; linarith
  obtain ⟨e, he, he1⟩ : ∃ e > 0, ∀ z ∈ Y, e < f z := by
    rcases Y.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨z, hz, hm⟩ := hY.exists_isMinOn h hf.continuousOn
      exact ⟨f z / 2, half_pos (hf0 z hz), fun y hy => (half_lt_self (hf0 z hz)).trans_le (hm hy)⟩
  obtain ⟨M, hM⟩ := hY.isBounded.exists_norm_le
  let L : ℝ := max M 0 + e + 1
  have hL : 0 ≤ max M 0 := le_max_right _ _
  let V : Set ℂ := {z | |z.re| < L ∧ z.im < L ∧ e - infDist z.re Jᶜ < z.im ∧ 0 < z.im}
  let O : Set ℂ := {z | |z.re| < L ∧ z.im < L ∧ e - infDist z.re Jᶜ < z.im}
  have o1 : IsOpen {z : ℂ | |z.re| < L} := isOpen_lt Complex.continuous_re.abs continuous_const
  have o2 : IsOpen {z : ℂ | z.im < L} := isOpen_lt Complex.continuous_im continuous_const
  have o3 : IsOpen {z : ℂ | e - infDist z.re Jᶜ < z.im} := isOpen_lt (continuous_const.sub hdc) Complex.continuous_im
  have o4 : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hVb : V ⊆ closedBall 0 (L + L) := fun z hz => by
    rw [mem_closedBall_zero_iff]
    have h1 := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_pos hz.2.2.2] at h1
    linarith [hz.1, hz.2.1]
  -- the level
  let m : ℝ := e + 1 / 2
  have hmL : m < L := by show e + 1 / 2 < max M 0 + e + 1; linarith
  have hlev : ∀ x : ℝ, |x| < L → ∀ y, m ≤ y → y < L → (⟨x, y⟩ : ℂ) ∈ V := fun x hx y h1 h2 => by
    have h3 := infDist_nonneg (x := x) (s := Jᶜ)
    have h1 : e + 1 / 2 ≤ y := h1
    exact ⟨hx, h2, by show e - infDist x Jᶜ < y; linarith, by show 0 < y; linarith⟩
  have hL0 : |(0 : ℝ)| < L := by rw [abs_zero]; show 0 < max M 0 + e + 1; linarith
  have hc : (⟨0, m⟩ : ℂ) ∈ V := hlev 0 hL0 m le_rfl hmL
  have hVc : IsPreconnected V := by
    refine isPreconnected_of_forall ⟨0, m⟩ fun z hz => ?_
    let B : Set ℂ := {w | |w.re| < L ∧ w.im = m}
    let E : Set ℂ := {w | w.re = z.re ∧ min z.im m ≤ w.im ∧ w.im ≤ max z.im m}
    have hB : IsPreconnected B := by
      have h1 : B = (fun x : ℝ => (⟨x, m⟩ : ℂ)) '' Ioo (-L) L := by
        ext w; constructor
        · rintro ⟨h1, h2⟩; exact ⟨w.re, abs_lt.1 h1, Complex.ext rfl h2.symm⟩
        · rintro ⟨x, hx, rfl⟩; exact ⟨abs_lt.2 hx, rfl⟩
      rw [h1]
      exact isPreconnected_Ioo.image _ (Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    have hE : IsPreconnected E := by
      have h1 : E = (fun y : ℝ => (⟨z.re, y⟩ : ℂ)) '' Icc (min z.im m) (max z.im m) := by
        ext w; constructor
        · rintro ⟨h1, h2⟩; exact ⟨w.im, h2, Complex.ext h1.symm rfl⟩
        · rintro ⟨x, hx, rfl⟩; exact ⟨rfl, hx⟩
      rw [h1]
      exact isPreconnected_Icc.image _ (Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    refine ⟨B ∪ E, union_subset ?_ ?_, Or.inl ⟨hL0, rfl⟩, Or.inr ⟨rfl, min_le_left _ _, le_max_left _ _⟩,
      hB.union ⟨z.re, m⟩ ⟨hz.1, rfl⟩ ⟨rfl, min_le_right _ _, le_max_right _ _⟩ hE⟩
    · rintro w ⟨h1, h2⟩; exact hlev w.re h1 w.im h2.ge (h2 ▸ hmL)
    · rintro w ⟨h1, h2, h3⟩
      have h4 : w.im < L := h3.trans_lt (max_lt hz.2.1 hmL)
      have h5 : |w.re| < L := h1 ▸ hz.1
      by_contra hwV
      rcases le_total m w.im with h6 | h6
      · exact hwV (hlev w.re h5 w.im h6 h4)
      · have h7 : z.im ≤ w.im := by
          rcases le_total z.im m with h8 | h8
          · rwa [min_eq_left h8] at h2
          · rw [min_eq_right h8] at h2
            exact absurd (hlev w.re h5 w.im h2 h4) hwV
        exact hwV ⟨h5, h4, by rw [h1]; exact hz.2.2.1.trans_le h7, hz.2.2.2.trans_le h7⟩
  refine ⟨V, O, o1.inter (o2.inter (o3.inter o4)), ⟨⟨_, hc⟩, hVc⟩, fun z hz => hz.2.2.2, ?_, fun x hx => ?_, o1.inter (o2.inter o3), fun z hz => ?_, fun z hz => ⟨hz.2.1, hz.2.2.1, hz.2.2.2, hz.1⟩⟩
  · exact (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (closure_minimal hVb isClosed_closedBall)
  · have h1 : closure V ⊆ {z : ℂ | e - infDist z.re Jᶜ ≤ z.im} := closure_minimal (fun z hz => hz.2.2.1.le) (isClosed_le (continuous_const.sub hdc) Complex.continuous_im)
    have h2 : e - infDist ((x : ℂ)).re Jᶜ ≤ ((x : ℂ)).im := h1 hx
    rw [Complex.ofReal_re, Complex.ofReal_im] at h2
    by_contra h3
    rw [infDist_zero_of_mem (show x ∈ Jᶜ from h3)] at h2
    linarith
  · have h1 := hM z hz
    have h2 := he1 z hz
    have h2 : e < z.im + infDist z.re Jᶜ := h2
    refine ⟨?_, ?_, by show e - infDist z.re Jᶜ < z.im; linarith⟩
    · have := Complex.abs_re_le_norm z
      show |z.re| < max M 0 + e + 1; linarith [le_max_left M 0]
    · have := (le_abs_self _).trans (Complex.abs_im_le_norm z)
      show z.im < max M 0 + e + 1; linarith [le_max_left M 0]

/-- **The inverse is continuous.** -/
theorem inv_cont {ψ : ℂ → ℂ} {p : ℂ} (hc : ContinuousOn ψ Pc) (hi : InjOn ψ Pc) (hl : Tendsto ψ (Bornology.cobounded ℂ ⊓ 𝓟 Pc) (𝓝 p)) {y : ℂ} (hy : y ∈ Pc) (hp : ψ y ≠ p)
    {O : Set ℂ} (hO : IsOpen O) (hyO : y ∈ O) : ∀ᶠ v in 𝓝 (ψ y), ∀ y' ∈ Pc, ψ y' = v → y' ∈ O := by
  obtain ⟨A, B, hA, hB, hyA, hpB, hd⟩ := t2_separation hp
  have h1 := eventually_inf_principal.1 (hl.eventually (hB.mem_nhds hpB))
  obtain ⟨M, -, hM⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1 h1
  have hZ : IsCompact ((Pc ∩ closedBall 0 M) \ O) := ((isCompact_closedBall (0 : ℂ) M).inter_left (isClosed_le continuous_const Complex.continuous_im)).diff hO
  have hW := (hZ.image_of_continuousOn (hc.mono fun z hz => hz.1.1)).isClosed
  have hyW : ψ y ∉ ψ '' ((Pc ∩ closedBall 0 M) \ O) := by
    rintro ⟨z, hz, e⟩; exact hz.2 ((hi hz.1.1 hy e) ▸ hyO)
  filter_upwards [hW.isOpen_compl.mem_nhds hyW, hA.mem_nhds hyA] with v h2 h3 y' h4 e
  by_contra h5
  rcases le_total M ‖y'‖ with h6 | h6
  · exact disjoint_left.1 hd h3 (e ▸ hM h6 h4)
  · exact h2 ⟨y', ⟨⟨h4, mem_closedBall_zero_iff.2 h6⟩, h5⟩, e⟩

/-- The map on the sphere. -/
def ups (ψ : ℂ → ℂ) (p : ℂ) : SphereMap := fun a => OnePoint.elim a (pt p) fun z => pt (ψ z)

theorem ups_cont {ψ : ℂ → ℂ} {p : ℂ} (hc : ContinuousOn ψ Pc) (hl : Tendsto ψ (Bornology.cobounded ℂ ⊓ 𝓟 Pc) (𝓝 p)) : ContinuousOn (ups ψ p) (closure half) := by
  have hpt : Continuous pt := OnePoint.continuous_coe
  intro a ha
  induction a using OnePoint.rec with
  | infty =>
    show Tendsto (ups ψ p) (𝓝[closure half] OnePoint.infty) (𝓝 (pt p))
    rw [nhdsWithin, OnePoint.nhds_infty_eq, Filter.tendsto_def]
    intro A hA
    have h1 := eventually_inf_principal.1 (hl.eventually (hpt.continuousAt.preimage_mem_nhds hA))
    refine mem_inf_principal.2 (mem_sup.2 ⟨mem_map.2 ?_, ?_⟩)
    · rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      filter_upwards [h1] with z hz hz' using hz (N27_4Fin.closure_half_im' hz')
    · exact mem_pure.2 fun _ => (mem_of_mem_nhds hA : pt p ∈ A)
  | coe z =>
    have hz : z ∈ Pc := N27_4Fin.closure_half_im' ha
    show Tendsto (ups ψ p) (𝓝[closure half] (z : OnePoint ℂ)) (𝓝 (pt (ψ z)))
    rw [nhdsWithin, OnePoint.nhds_coe_eq, Filter.tendsto_def]
    intro A hA
    have h1 := eventually_nhdsWithin_iff.1 ((hc z hz).tendsto.eventually (hpt.continuousAt.preimage_mem_nhds hA))
    refine mem_inf_principal.2 (mem_map.2 ?_)
    filter_upwards [h1] with y hy hy' using hy (N27_4Fin.closure_half_im' hy')

theorem ups_inj {ψ : ℂ → ℂ} {p : ℂ} (hi : InjOn ψ Pc) (hp : ∀ z ∈ Pc, ψ z ≠ p) : InjOn (ups ψ p) (closure half) := by
  intro a ha a' ha' e
  induction a using OnePoint.rec with
  | infty =>
    induction a' using OnePoint.rec with
    | infty => rfl
    | coe z => exact absurd (OnePoint.coe_injective e).symm (hp z (N27_4Fin.closure_half_im' ha'))
  | coe z =>
    induction a' using OnePoint.rec with
    | infty => exact absurd (OnePoint.coe_injective e) (hp z (N27_4Fin.closure_half_im' ha))
    | coe z' => rw [hi (N27_4Fin.closure_half_im' ha) (N27_4Fin.closure_half_im' ha') (OnePoint.coe_injective e)]

/-- **One tube.** -/
theorem tubeOne : TubeOne := by
  intro S N hS hSc h0 hSH hSC hN hSN
  obtain ⟨ψ, J, p, Γ, F⟩ := exists_psi hS hSc h0 hSH hSC hN hSN
  have hO := F.ord
  have hp : ∀ z ∈ Pc, ψ z ≠ p := fun z hz => by have := hO.off 0 le_rfl z hz; rwa [hO.zero] at this
  have hpH : p ∈ H := by have := hO.pH 0 le_rfl; rwa [hO.zero] at this
  obtain ⟨β, hβ, hβ0⟩ := hO.lift F.mem
  -- the preimage of the compact set
  let Y : Set ℂ := Pc ∩ ψ ⁻¹' S
  have hSY : ∀ z ∈ S, ∃ y ∈ Y, ψ y = z ∧ (y ∈ H ∨ ∃ x ∈ J, (x : ℂ) = y) := fun z hz => by
    have h1 := (F.cov z hz).self_of_nhds
    rcases eq_or_lt_of_le (show 0 ≤ z.im from hSH hz) with h | h
    · have e : (z.re : ℂ) = z := Complex.ext (by simp) (by simpa using h)
      obtain ⟨y, hy, e'⟩ := h1.2 _ e
      rw [e] at e'
      exact ⟨y, ⟨by simp [Pc], by show ψ y ∈ S; rw [e']; exact hz⟩, e', Or.inr ⟨y, hy, rfl⟩⟩
    · obtain ⟨y, hy, e'⟩ := h1.1 h
      exact ⟨y, ⟨H_sub_Pc hy, by show ψ y ∈ S; rw [e']; exact hz⟩, e', Or.inl hy⟩
  have hYJ : ∀ x : ℝ, (x : ℂ) ∈ Y → x ∈ J := fun x hx => by
    obtain ⟨y, hy, e, h⟩ := hSY _ hx.2
    have e1 := hO.inj hy.1 hx.1 e
    rcases h with h | ⟨x', hx', e2⟩
    · rw [e1] at h
      have h : 0 < ((x : ℂ)).im := h
      rw [Complex.ofReal_im] at h; exact absurd h (lt_irrefl _)
    · rw [e1] at e2; rwa [← Complex.ofReal_injective e2]
  have hpS : p ∉ S := fun h => by obtain ⟨y, hy, e, -⟩ := hSY p h; exact hp y hy.1 e
  have hYc : IsCompact Y := by
    refine Metric.isCompact_of_isClosed_isBounded (hO.cont.preimage_isClosed_of_isClosed (isClosed_le continuous_const Complex.continuous_im) hS.isClosed) ?_
    have h1 := eventually_inf_principal.1 (hO.lim.eventually (hS.isClosed.isOpen_compl.mem_nhds hpS))
    obtain ⟨M, -, hM⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1 h1
    refine isBounded_iff_forall_norm_le.2 ⟨M, fun y hy => ?_⟩
    by_contra h
    exact hM (not_le.1 h).le hy.1 hy.2
  have hJn : (Jᶜ).Nonempty := by
    by_contra h
    have hall : ∀ x : ℝ, (ψ x).im = 0 := fun x => hO.real x (by_contra fun h' => h ⟨x, h'⟩)
    have h1 : Tendsto (fun x : ℝ => ψ x) atTop (𝓝 p) := by
      refine hO.lim.comp (tendsto_inf.2 ⟨?_, tendsto_principal.2 (Eventually.of_forall fun x => by simp [Pc])⟩)
      rw [← tendsto_norm_atTop_iff_cobounded]
      simpa using tendsto_abs_atTop_atTop
    have h2 := tendsto_nhds_unique ((Complex.continuous_im.tendsto p).comp h1) (tendsto_const_nhds.congr fun x => (hall x).symm)
    have h3 : 0 < p.im := hpH
    exact h3.ne' h2
  obtain ⟨V, O, v1, v2, v3, v4, v5, o1, o2, o3⟩ := exists_win F.opn hJn hYc inter_subset_left hYJ
  have h0Y : (0 : ℂ) ∈ Y := ⟨by simp [Pc], by show ψ 0 ∈ S; rw [F.zero]; exact h0⟩
  have hflat : ∀ y ∈ O, ∃ r > 0, H ∩ ball y r ⊆ V := fun y hy => by
    obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 o1 y hy
    exact ⟨r, hr, fun z hz => o3 ⟨hz.1, h hz.2⟩⟩
  let τ : Tube := ⟨ψ, β, J, ⟨V, v1⟩⟩
  refine ⟨τ, ?_, ?_, ?_⟩
  · exact
      { diff := F.diff
        maps := hO.maps
        lift := hβ
        opn := F.opn
        mem := F.mem
        zero := F.zero
        real := fun x hx => ⟨hO.real x hx, hβ0 x hx⟩
        mono := fun x hx y hy hxy => hO.mono hxy (hO.real x hx) (hO.real y hy)
        ext := ⟨ups ψ p, ups_cont hO.cont hO.lim, ups_inj hO.inj hp, fun z _ => rfl, ⟨p, hpH, rfl⟩⟩
        wall := F.wall
        reg := ⟨v1, v2⟩
        up := v3
        bdd := v4
        flat := v5
        root := hflat 0 (o2 h0Y) }
  · obtain ⟨C, hC, hCN, h⟩ := F.tube
    exact ⟨C, hC, hCN, h⟩
  · have h1 : ∀ z ∈ S, ∃ B : Set ℂ, IsOpen B ∧ z ∈ B ∧ ∀ z' ∈ B, (z' ∈ H → ∃ y ∈ V, ψ y = z') ∧ ∀ x : ℝ, (x : ℂ) = z' → ∃ y ∈ J, ψ y = x ∧ (y : ℂ) ∈ O := fun z hz => by
      obtain ⟨y, hy, e, -⟩ := hSY z hz
      have h2 := inv_cont hO.cont hO.inj hO.lim hy.1 (hp y hy.1) o1 (o2 hy)
      rw [e] at h2
      obtain ⟨B, hB, hBo, hzB⟩ := _root_.eventually_nhds_iff.1 ((F.cov z hz).and h2)
      refine ⟨B, hBo, hzB, fun z' hz' => ⟨fun h => ?_, fun x hx => ?_⟩⟩
      · obtain ⟨y', h3, h4⟩ := (hB z' hz').1.1 h
        exact ⟨y', o3 ⟨h3, (hB z' hz').2 y' (H_sub_Pc h3) h4⟩, h4⟩
      · obtain ⟨y', h3, h4⟩ := (hB z' hz').1.2 x hx
        exact ⟨y', h3, h4, (hB z' hz').2 y' (by simp [Pc]) (h4.trans hx)⟩
    choose! B hBo hzB hB using h1
    refine ⟨⋃ z ∈ S, B z, isOpen_biUnion hBo, fun z hz => mem_iUnion₂.2 ⟨z, hz, hzB z hz⟩, ?_, fun x hx => ?_⟩
    · rintro z' ⟨hz', hH⟩
      obtain ⟨z, hz, h2⟩ := mem_iUnion₂.1 hz'
      exact (hB z hz z' h2).1 hH
    · obtain ⟨z, hz, h2⟩ := mem_iUnion₂.1 hx
      obtain ⟨y, h3, h4, h5⟩ := (hB z hz x h2).2 x rfl
      exact ⟨y, h3, h4, hflat _ h5⟩

end Tte

/-- **Countably many tubes are enough.** -/
theorem tubeExists : TubeExists := Tte.tubeExists_of Tte.tubeOne

end IGBlueprint.Lib.N72_8Fin.Tsn
