import IGBlueprint.Lib.N53_1FinGenClk

/-!
# Node 53.1: the cap at a contact

`Vis.cap`: at a contact where the path leaves the line again, the caps of 36.1, read in the half-plane, are caps of the flow path in the sense of `Cap`, as small as one
likes, and their stages come along the path to the contact and go on along it.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (ang)
open IGBlueprint.Lib.N28_2Fin (IsPath)
open IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N63_3Fin (Rcn seat_rcn)

theorem argOf_div {x y : ℝ} {z w : ℂ} (h : ArgOf x (z * w)) (hz : ArgOf y z) : ArgOf (x - y) w := by
  have hw : w ≠ 0 := right_ne_zero_of_mul h.1
  refine ⟨hw, ?_⟩
  have h1 : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz.1
  have h2 := h.2
  have h3 : cis x = cis y * cis (x - y) := by
    unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h4 : cis y ≠ 0 := by unfold cis; exact Complex.exp_ne_zero _
  rw [norm_mul, h3] at h2
  nth_rewrite 1 [hz.2] at h2
  push_cast at h2
  refine mul_left_cancel₀ (mul_ne_zero h1 h4) ?_
  rw [h2]; ring

theorem coord_sh {U V : Window} {f : ℂ → ℂ} {α : ℂ → ℝ} (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V)) (hm : MapsTo f (points V) (points U))
    (hα : ContinuousOn α (points V)) (σ : ℝ) (h : Fld U) (c : ℝ) : coordField V f α σ (shift h c) = shift (coordField V f α σ h) c := by
  unfold coordField
  rw [PlaneTurn.pullAdd_shift hd hi hm (g := fun z => -σ * α z) (continuousOn_const.mul hα) c 0 (fun z _ => (sub_zero _).symm) h, sub_zero]

/-- **The field in a cap**, read in the half-plane. -/
theorem cap_field {U : Window} {h : HField} {T₀ : Fld U} {d : Receiver} {F T : ℂ → ℂ} {b a₁ : ℂ → ℝ} {χ c : ℝ} (hc : d.cap ≤ hWin)
    (Fd : DifferentiableOn ℂ F (points d.cap)) (Fi : InjOn F (points d.cap)) (Fm : MapsTo F (points d.cap) (points U)) (Fl : Lift (points d.cap) F b)
    (Td : DifferentiableOn ℂ T (halfDisk 2)) (Ti : InjOn T (halfDisk 2)) (Tm : MapsTo T (halfDisk 2) (points d.cap)) {f : ℂ → ℂ}
    (hf : ∀ z ∈ halfDisk 2, f z = F (T z)) (hl : Lift (halfDisk 2) f a₁) (hh : restrictField d.cap h = coordField d.cap F b χ T₀) :
    Lift (halfDisk 2) T (fun z => a₁ z - b (T z)) ∧
      coordField (hCap 2) T (fun z => a₁ z - b (T z)) χ (shift h c) = coordField (hCap 2) f a₁ χ (shift T₀ c) := by
  have ho : IsOpen (halfDisk 2) := N26_2.isOpen_halfDisk 2
  have hp : points (hCap 2) = halfDisk 2 := cap_pts 2
  have hac : ContinuousOn (fun z => a₁ z - b (T z)) (halfDisk 2) := hl.1.sub (Fl.1.comp Td.continuousOn Tm)
  refine ⟨⟨hac, fun z hz => ?_⟩, ?_⟩
  · refine argOf_div (z := deriv F (T z)) ?_ (Fl.2 _ (Tm hz))
    have h1 : f =ᶠ[𝓝 z] F ∘ T := by filter_upwards [ho.mem_nhds hz] with v hv using hf v hv
    have h2 : deriv f z = deriv F (T z) * deriv T z := by
      rw [h1.deriv_eq]
      exact deriv_comp z (Fd.differentiableAt (d.cap.isOpen.mem_nhds (Tm hz))) (Td.differentiableAt (ho.mem_nhds hz))
    rw [← h2]; exact hl.2 z hz
  · rw [← hp] at Td Ti Tm hac
    have hfd : DifferentiableOn ℂ f (points (hCap 2)) := (Fd.comp Td Tm).congr fun z hz => hf z (hp ▸ hz)
    have hfi : InjOn f (points (hCap 2)) := fun z hz w hw e => by
      rw [hf z (hp ▸ hz), hf w (hp ▸ hw)] at e; exact Ti hz hw (Fi (Tm hz) (Tm hw) e)
    have hfm : MapsTo f (points (hCap 2)) (points U) := fun z hz => by rw [hf z (hp ▸ hz)]; exact Fm (Tm hz)
    rw [coord_sh Td Ti (fun z hz => hc (Tm hz)) hac, coord_sh hfd hfi hfm (hp ▸ hl.1), ← pull_restrict hc χ Td Ti Tm hac, hh]
    congr 1
    unfold coordField
    rw [N4_6FieldCompose.pullAdd_comp Fd Fi Fm (Fl.1.const_mul _) Td Ti Tm (hac.const_mul _)]
    exact N14_1.pullAdd_congrOn (fun z hz => (hf z (hp ▸ hz)).symm) (fun z _ => by ring) _

variable {K : ℝ} {e : Side} {S : Set Sample} {h : HField} {β : ℝ → ℂ} {t s₀ s₁ x₀ s' t' : ℝ} {U O : Window} {T₀ : Fld U} {d : Receiver} {A C : Passage} {σ : ℝ → ℝ}

theorem cap_le' : d.cap ≤ hWin := fun z hz => by
  have h1 : z ∈ points d.cap := hz
  rw [cap_points] at h1; exact h1.1

/-- **The caps of a flow path at a contact.** -/
theorem Vis.cap (V : Vis (dual K) (ang e) S h β t s₀ s₁ x₀ T₀ d A C s' t' O σ) (h0 : 0 ≤ s₀) (hlt : t < s₁) (hi : InjOn β (Icc s₀ s₁)) {D : ℝ}
    (hD : A.signed C (dual K) s' t' d.s.opp D) (hD0 : 0 < d.s.opp.sign * D) {N : Set ℂ} (hN : N ∈ 𝓝 (β t)) :
    ∃ r₀ ∈ Ioc s₀ t, ∃ s ρ X g f α, Cap K S h e β r₀ N s ρ X g f α ∧ ∃ t₁ ∈ Ico (0 : ℝ) 1, ∃ t₂ ∈ Ioo t₁ 1, ∃ τ, τ 0 = r₀ ∧ τ t₁ = t ∧ τ t₂ ≤ s₁ ∧ Rid X f β 0 t₂ τ := by
  have hR := V.rcn
  obtain ⟨r₁, hr₁, L, ρ, hS⟩ := seat_rcn hR one_pos
  have mt : t ∈ Icc s₀ s₁ := ⟨V.lt.le, V.le⟩
  have m0 : s₀ ∈ Icc s₀ s₁ := ⟨le_rfl, V.lt.le.trans V.le⟩
  have m1 : s₁ ∈ Icc s₀ s₁ := ⟨V.lt.le.trans V.le, le_rfl⟩
  have hσ0 : σ s₀ < t' := V.time ▸ V.mono m0 mt V.lt
  have hσ1 : t' < σ s₁ := V.time ▸ V.mono mt m1 hlt
  have hx0 : x₀ ≠ 0 := fun h => by have := V.side; rw [h, mul_zero] at this; exact lt_irrefl _ this
  have hopp : d.s.opp.opp = d.s := by cases d.s <;> rfl
  have hs0 := seat_zero hS
  -- the radius
  obtain ⟨r', hr'0, hr'1, hlate, hrx, hrN⟩ : ∃ r' > 0, r' < r₁ ∧ (∀ z ∈ lid r', ∀ u ∈ C.I, C.pos u = seat d x₀ z → σ s₀ < u) ∧ r' < |x₀| ∧
      ∀ z ∈ lid r', (x₀ : ℂ) + z ∈ N := by
    obtain ⟨ε₁, hε₁, h1⟩ := N36_1Fin.far V.fresh.2.1 hσ0
    obtain ⟨δ₁, hδ₁, k1⟩ : ∃ δ > 0, ∀ z ∈ base r₁, ‖z‖ < δ → dist (seat d x₀ z) (A.pos s') < ε₁ := by
      have h3 := hS.chart.cont 0 ⟨le_rfl, by rw [norm_zero]; exact hS.chart.pos⟩
      obtain ⟨δ, hδ, h4⟩ := Metric.continuousWithinAt_iff.1 h3 _ hε₁
      exact ⟨δ, hδ, fun z hz hzd => by have := h4 hz (by rwa [dist_zero_right]); rwa [hs0] at this⟩
    obtain ⟨δ₂, hδ₂, k2⟩ := Metric.mem_nhds_iff.1 (V.at_ ▸ hN)
    set m := min (min r₁ δ₁) (min |x₀| δ₂) with hm
    have hm0 : 0 < m := lt_min (lt_min hS.chart.pos hδ₁) (lt_min (abs_pos.2 hx0) hδ₂)
    have b1 : m ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
    have b2 : m ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
    have b3 : m ≤ |x₀| := (min_le_right _ _).trans (min_le_left _ _)
    have b4 : m ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
    have b5 := half_lt_self hm0
    refine ⟨m / 2, half_pos hm0, b5.trans_le b1, fun z hz u hu hut => ?_, b5.trans_le b3, fun z hz => k2 ?_⟩
    · by_contra h2
      have h3 := k1 z (lid_base (b5.trans_le b1) hz) (hz.2.trans_lt (b5.trans_le b2))
      rw [← hut] at h3
      have h4 := h1 u hu (not_lt.1 h2)
      rw [← V.fresh.2.2] at h4
      exact absurd h3 (not_lt.2 h4)
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hz.2.trans_lt (b5.trans_le b4)
  -- the window
  have hWo : IsOpen (points O ∩ seat d x₀ '' halfDisk r') := O.isOpen.inter (seat_open hS hr'1.le)
  let W : Window := ⟨points O ∩ seat d x₀ '' halfDisk r', hWo⟩
  have hWO : W ≤ O := fun z hz => hz.1
  have hclr : A.clearSide s' d.s.opp W := by
    obtain ⟨-, f, hf, -⟩ := id hD
    refine ⟨f, hf, ?_⟩
    filter_upwards [clear_disc hS hf hr'0 hr'1.le, O.isOpen.mem_nhds V.Omem] with z h1 h2 h3
    exact ⟨h2, h1 h3⟩
  obtain ⟨R, i1, -, i3, X, g, hX, hXS, heq⟩ := V.land _ D hD hD0 W hWO hclr _ (N62_8Fin.wall_nhds hS)
  rw [hopp] at hX hXS
  obtain ⟨q1, q2⟩ := Prod.mk.inj heq
  have hi0 := i1
  obtain ⟨j1, j2, j3, ⟨e1, e2, -, -⟩, jA, jC, ⟨x, y, ⟨-, f1, f2, f3, -, f4, f5, -⟩, -⟩, ⟨u, hu, v, hv, -, hvi, hdis, hbnk, harc⟩, -, -⟩ := hi0
  rw [j1] at f1 f2 f3
  have hRl : Lift (halfDisk 2) R.chart.f R.arg := by have := j2.1; rwa [j1] at this
  obtain ⟨P, hB⟩ := exists_back hS hr'1 f1 f3 (j3.trans fun z hz => hz.2)
  have hPb : ∀ z ∈ closure (halfDisk 2), P z ∈ base r₁ := fun z hz => lid_base hr'1 (hB.mem z hz)
  have hPi : InjOn P (closure (halfDisk 2)) := fun z hz z' hz' he => f2 hz hz' (by rw [← hB.eq z hz, ← hB.eq z' hz', he])
  have h0m : (0 : ℂ) ∈ closure (halfDisk 2) := N36_1Fin.zero_mem_cap
  have hrm : ∀ x : ℝ, |x| ≤ 2 → (x : ℂ) ∈ closure (halfDisk 2) := fun x hx => N36_1Fin.real_mem_cap (abs_le.1 hx)
  set T : ℂ → ℂ := fun z => (x₀ : ℂ) + P z with hT
  -- points of the path in the half disc
  have hview : ∀ r ∈ Icc s₀ s₁, ∀ z ∈ closure (halfDisk 2), C.pos (σ r) = R.chart.f z → T z = β r := fun r hr z hz he => by
    obtain ⟨h1, -, h2⟩ := V.mem r hr
    refine pt_inj (hR.inj (hS.rim _ (hPb z hz)) h1 ?_)
    rw [F_eq hR.maps (hS.rim _ (hPb z hz)), h2, he, ← hB.eq z hz]; rfl
  have hiI : R.incoming ∈ C.I := jC ⟨le_rfl, (e2.1.trans e2.2.le)⟩
  have hin0 : σ s₀ < R.incoming := hlate _ (hB.mem 0 h0m) _ hiI (by rw [f5.symm, hB.eq 0 h0m])
  obtain ⟨r₀, hr₀, hσr⟩ := intermediate_value_Icc V.lt.le (V.cont.mono (Icc_subset_Icc_right V.le)) (show R.incoming ∈ Icc (σ s₀) (σ t) from ⟨hin0.le, V.time ▸ e2.1⟩)
  have hr₀0 : s₀ < r₀ := lt_of_le_of_ne hr₀.1 fun h => by rw [← h] at hσr; exact hin0.ne hσr
  have mr₀ : r₀ ∈ Icc s₀ s₁ := ⟨hr₀.1, hr₀.2.trans V.le⟩
  have hT0 : T 0 = β r₀ := hview r₀ mr₀ 0 h0m (by rw [hσr, ← f5])
  have hTc : ContinuousOn T (closure (halfDisk 2)) := continuousOn_const.add hB.cont
  have hTi : InjOn T (closure (halfDisk 2)) := fun z hz z' hz' he => hPi hz hz' (add_left_cancel he)
  have hTd : DifferentiableOn ℂ T (halfDisk 2) := (differentiableOn_const _).add hB.diff
  have hTu : MapsTo T (halfDisk 2) H := fun z hz => by
    have h1 : 0 < (P z).im := (hB.up hz).1
    show 0 < ((x₀ : ℂ) + P z).im; simpa using h1
  -- the wall
  have hTw : ∀ x ∈ d.s.ray, |x| ≤ 2 → (T (x : ℝ)).im = 0 := fun x hx hx2 => by
    obtain ⟨_, ⟨p, hp, rfl⟩, he⟩ := i3 ⟨_, ⟨x, ⟨by rw [hopp]; exact hx, abs_le.1 hx2⟩, rfl⟩, rfl⟩
    rw [← hB.eq _ (hrm x hx2), ← (hS.chart.mem p hp).2] at he
    show ((x₀ : ℂ) + P (x : ℝ)).im = 0
    rw [← hS.chart.inj (real_mem_base hp) (hPb _ (hrm x hx2)) he]; simp
  have hgr := grows (s := d.s) hTc hTd hTu (hTi.mono subset_closure) hTw
  have hT0s : 0 < d.s.sign * (T 0).re := by
    have h1 : |(P 0).re| < |x₀| := (Complex.abs_re_le_norm _).trans_lt ((hB.mem 0 h0m).2.trans_lt hrx)
    have h2 : (T 0).re = x₀ + (P 0).re := by simp [hT]
    have h3 := V.side
    rw [h2]
    rw [abs_lt] at h1
    cases hs : d.s <;> rw [hs] at h3 <;> simp only [Side.sign] at h3 ⊢
    · rw [abs_of_neg (by linarith)] at h1; linarith [h1.1, h1.2]
    · rw [abs_of_pos (by linarith)] at h1; linarith [h1.1, h1.2]
  -- the arc
  have hTa : ∀ x ∈ d.s.opp.ray, |x| ≤ 2 → T (x : ℝ) ∈ β '' Ico s₀ r₀ := fun x hx hx2 => by
    obtain ⟨m, hm, he⟩ := harc ⟨_, ⟨x, ⟨hx, abs_le.1 hx2⟩, rfl⟩, rfl⟩
    have hmI : m ∈ C.I := V.pathC.ord.out hv hiI ⟨hm.1, hm.2.le⟩
    have h1 := hlate _ (hB.mem _ (hrm x hx2)) m hmI (he.trans (hB.eq _ (hrm x hx2)).symm)
    obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc hr₀.1 (V.cont.mono (Icc_subset_Icc_right mr₀.2)) (show m ∈ Icc (σ s₀) (σ r₀) from ⟨h1.le, hσr ▸ hm.2.le⟩)
    have hr' : r ∈ Icc s₀ s₁ := ⟨hr.1, hr.2.trans mr₀.2⟩
    refine ⟨r, ⟨hr.1, lt_of_le_of_ne hr.2 fun h => ?_⟩, (hview r hr' _ (hrm x hx2) he).symm⟩
    have := hm.2; rw [h, hσr] at this; exact lt_irrefl _ this
  have hoff : Disjoint (T '' halfDisk 2) (β '' Icc s₀ r₀) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨r, hr, he⟩
    have hr' : r ∈ Icc s₀ s₁ := ⟨hr.1, hr.2.trans mr₀.2⟩
    refine Set.disjoint_left.1 hdis ⟨z, hz, rfl⟩ (Or.inr ⟨σ r, ⟨(V.mem r hr').2.1, ?_⟩, ?_⟩)
    · show σ r ≤ R.incoming
      rw [← hσr]; exact V.mono.monotoneOn hr' mr₀ hr.2
    · rw [(V.view hr').2, he, ← hB.eq z (subset_closure hz)]
      show seat d x₀ ((x₀ : ℂ) + P z - x₀) = _
      rw [add_sub_cancel_left]
  -- the field
  have hTm : MapsTo T (halfDisk 2) (points d.cap) := fun z hz => hS.cap ⟨(hB.up hz).1, by
    rw [mem_ball_zero_iff]; exact (hPb z (subset_closure hz)).2⟩
  have hcF : InjOn (localCoord d.F) (points d.cap) := fun z hz w hw he => by
    have h1 : ∀ v ∈ points d.cap, pt v ∈ d.rim := fun v hv => by
      rw [cap_points] at hv
      exact mem_rim hR.pos (le_of_lt hv.1) (by have := hv.2; rw [mem_ball, dist_eq_norm] at this; exact this.le)
    refine pt_inj (hR.inj (h1 z hz) (h1 w hw) ?_)
    rw [F_eq hR.maps (h1 z hz), F_eq hR.maps (h1 w hw)]; exact congrArg pt he
  have hcM : MapsTo (localCoord d.F) (points d.cap) (points U) := fun v hv => by
    rw [cap_points] at hv
    exact value_mem hR.maps (mem_rim hR.pos (le_of_lt hv.1) (by have := hv.2; rw [mem_ball, dist_eq_norm] at this; exact this.le))
  have hfT : ∀ z ∈ halfDisk 2, R.chart.f z = localCoord d.F (T z) := fun z hz => (hB.eq z (subset_closure hz)).symm
  obtain ⟨hlT, hfe⟩ := cap_field (χ := chi (dual K)) (c := ang e * chi (dual K)) cap_le' hR.diff hcF hcM hR.lift hTd (hTi.mono subset_closure) hTm hfT hRl V.field
  have hfld : restrictField (hCap 2) g = coordField (hCap 2) T (fun z => R.arg z - d.arg (T z)) (chi (dual K)) (shift h (ang e * chi (dual K))) := by
    rw [hfe, ← q2, show ang e * chi (dual K) = -C.offset by rw [V.offset, neg_neg]]
    show coordField (hCap 2) R.chart.f R.arg (chi (dual K)) (shift (restrictField W (restrictField O T₀)) (-C.offset)) = _
    rw [N21_2.restrictField_trans hWO V.Ole, ← N21_2.restrict_shift (fun z hz => V.Ole (hWO hz))]
    have hp : points (hCap 2) = halfDisk 2 := cap_pts 2
    exact pull_restrict (fun z hz => V.Ole (hWO hz)) _ (by rw [hp]; exact f3) (by rw [hp]; exact f2.mono subset_closure)
      (fun z hz => by rw [hp] at hz; exact j3 ⟨z, hz, rfl⟩) (by rw [hp]; exact hRl.1) _
  have hcap : Cap K S h e β r₀ N d.s _ X g T (fun z => R.arg z - d.arg (T z)) :=
    ⟨hX, hXS, hTc, hTi, hTd, hlT, hTu, fun z hz => hrN _ (hB.mem z hz), hT0, fun x hx hx2 => ⟨hTw x hx hx2, hT0s.trans (hgr x hx hx2)⟩,
      ⟨s₀, ⟨h0, hr₀0⟩, hi.mono (Icc_subset_Icc_right mr₀.2), hTa, hoff⟩, hfld⟩
  refine ⟨r₀, ⟨hr₀0, hr₀.2⟩, d.s, _, X, g, T, _, hcap, ?_⟩
  -- the stage comes along the path
  obtain ⟨v₁, hv₁, hv₁'⟩ := exists_between (lt_min e2.2 hσ1)
  have hv1a := hv₁'.trans_le (min_le_left _ _)
  have hv1b := hv₁'.trans_le (min_le_right _ _)
  obtain ⟨ς, ςc, ςm, hς, hς'⟩ := inv_clk (V.lt.le.trans V.le) V.cont V.mono
  have hsub : Icc R.incoming v₁ ⊆ Icc (σ s₀) (σ s₁) := Icc_subset_Icc hin0.le hv1b.le
  have hCi : InjOn C.pos (Icc R.incoming v₁) := fun a ha b hb he => by
    obtain ⟨a1, a2⟩ := hς a (hsub ha); obtain ⟨b1, b2⟩ := hς b (hsub hb)
    have h1 := V.mem _ a1; have h2 := V.mem _ b1
    rw [a2] at h1; rw [b2] at h2
    have h3 := hi a1 b1 (pt_inj (hR.inj h1.1 h2.1 (by rw [h1.2.2, h2.2.2, he])))
    rw [← a2, ← b2, h3]
  obtain ⟨u₁, hu₁, τ, τ0, τ1, τc, τm, τa⟩ := inc_ride V.pathC i1 q1 hX.inj hX.start hX.finite hCi ⟨e2.1.trans_lt hv₁, hv1a⟩
  have hτI : MapsTo τ (Icc 0 u₁) (Icc R.incoming v₁) := fun u hu =>
    ⟨τ0 ▸ τm.monotoneOn ⟨le_rfl, hu₁.1.le⟩ hu hu.1, τ1 ▸ τm.monotoneOn hu ⟨hu₁.1.le, le_rfl⟩ hu.2⟩
  obtain ⟨t₁, ht₁, hτt⟩ := intermediate_value_Icc hu₁.1.le τc (show t' ∈ Icc (τ 0) (τ u₁) from ⟨τ0 ▸ e2.1, τ1 ▸ hv₁.le⟩)
  have ht1' : t₁ < u₁ := lt_of_le_of_ne ht₁.2 fun h => by rw [h, τ1] at hτt; exact hv₁.ne hτt.symm
  refine ⟨t₁, ⟨ht₁.1, ht1'.trans hu₁.2⟩, u₁, ⟨ht1', hu₁.2⟩, ς ∘ τ, ?_, ?_, ?_, ςc.comp τc fun u hu => hsub (hτI hu), ςm.comp τm fun u hu => hsub (hτI hu), fun u hu => ?_⟩
  · show ς (τ 0) = r₀
    rw [τ0, ← hσr, hς' r₀ mr₀]
  · show ς (τ t₁) = t
    rw [hτt, ← V.time, hς' t mt]
  · exact (hς _ (hsub (hτI ⟨hu₁.1.le, le_rfl⟩))).1.2
  · obtain ⟨z, z1, z2, z3⟩ := τa u hu
    obtain ⟨a1, a2⟩ := hς _ (hsub (hτI hu))
    exact ⟨z, z1, z2, hview _ a1 z (base_sub_closure z1) (by rw [a2, z3])⟩

end IGBlueprint.Lib.N53_1Fin
