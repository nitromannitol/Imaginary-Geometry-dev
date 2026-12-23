import IGBlueprint.Lib.N37_4FinTipGix
import IGBlueprint.Lib.N37_4FinTipMat
import IGBlueprint.Lib.N37_4FinTipJon
import IGBlueprint.Lib.N37_4FinEph

/-!
# Node 37.4: the ray after a free tip is read in the view, for one sample

`TauAt`: the inlay `τ` of an index, which depends on the ray only through its past at the tip (`tau_unique`), and `tauF`, one choice for each index.
`BGood`: the chord and its field are read in all these inlays. `end_one`: then the ray continues along the path of the field in the view.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N37_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N62_7Fin
open IGBlueprint.Lib.N27_1Fin (kcap)
open IGBlueprint.Lib.N28_2P2 (Inlay launchOf)
open IGBlueprint.Lib.N28_2Fin (Fine low_alive)

variable {p : Seed} {E : PlaneRay} {T : ℝ} {N : Nest} {v : SlitView} {i : Chx}

/-- The inlay of the index `i` for a ray with the past `E` at the time `T`. -/
def TauAt (p : Seed) (E : PlaneRay) (T : ℝ) (N : Nest) (v : SlitView) (i : Chx) (x : (ℂ → ℂ) × (ℂ → ℝ)) : Prop :=
  ∃ (e : PlaneRay) (T' : ℝ) (a : Stage) (t : ℝ≥0) (σ : ℝ → ℝ), e.absolute T = E ∧ (i.s : ℝ) < T ∧ Rgl p.q a ∧ PClk p.ρ e i T T' a t σ ∧
    InjOn (i.χ p.ρ e) H ∧ Inlay i.N₁ (x.1 '' H) (x.1 Complex.I) x.1 x.2 ∧ MapsTo x.1 H (points N.middle.inside) ∧
    ∀ z ∈ H, localCoord v.f (x.1 z) = i.χ p.ρ e (a.unzip t z)

theorem abs_mono {e e' : PlaneRay} {s : ℝ} (h : e.absolute T = e'.absolute T) (hs : s ≤ T) : e.absolute s = e'.absolute s := by
  rw [← N22_1Fin.absolute_absolute e hs, ← N22_1Fin.absolute_absolute e' hs, h]

theorem abs_eta {e e' : PlaneRay} {u : ℝ} (h : e.absolute T = e'.absolute T) (hu : u ≤ T) : e.η u = e'.η u := by
  have h2 : e.η (min T u) = e'.η (min T u) := congrArg (fun e : PlaneRay => e.η u) h
  rwa [min_eq_right hu] at h2

/-- **The inlay depends on the past only.** -/
theorem tau_unique (hi : i.Ok) {B : Window} (hv : v.valid B) (hN : N.valid) {x x' : (ℂ → ℂ) × (ℂ → ℝ)} (h : TauAt p E T N v i x) (h' : TauAt p E T N v i x') :
    EqOn x.1 x'.1 (closure (points i.N₁.outer.inside)) ∧ EqOn x.1 x'.1 H := by
  obtain ⟨e, T', a, t, σ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  obtain ⟨e', T₁, a', t', σ', k1, -, k3, k4, -, k6, k7, k8⟩ := h'
  have he : e.absolute T = e'.absolute T := h1.trans k1.symm
  have hχ : ∀ z, i.χ p.ρ e' z = i.χ p.ρ e z := fun z => by rw [Chx.χ_past (abs_mono he h2.le)]
  obtain ⟨rfl, hu⟩ := clk_unzip h4 k4 h2 h3 k3 hχ h5 fun u hu => (abs_eta he hu).symm
  have hMH : points N.middle.inside ⊆ H := N4_1.inside_le_hWin hN.2.1
  have hH : EqOn x.1 x'.1 H := fun z hz => (view_conf hv).2.injOn (hMH (h7 hz)) (hMH (k7 hz)) (by rw [h8 z hz, k8 z hz, hχ, hu hz])
  have ho : points i.N₁.outer.inside ⊆ H := N4_1.inside_le_hWin hi.valid₁.2.2.1
  exact ⟨(hH.mono ho).of_subset_closure h6.cont k6.cont subset_closure subset_rfl, hH⟩

/-- One choice of the inlay. -/
def tauF (p : Seed) (E : PlaneRay) (T : ℝ) (N : Nest) (v : SlitView) (i : Chx) : (ℂ → ℂ) × (ℂ → ℝ) := Classical.epsilon (TauAt p E T N v i)

/-- **Good chords for the view.** -/
structure BGood (p : Seed) (E : PlaneRay) (T : ℝ) (N : Nest) (v : SlitView) (G : Fld N.middle.inside → Curve) (x : Curve × HField) : Prop where
  core : Core x.1
  read : G (restrictField N.middle.inside x.2) = x.1.through N.inner.edge.trace
  inl : ∀ i : Chx, i.Ok → (∃ y, TauAt p E T N v i y) →
    rdr p.q i.N₁ ((launchOf .bare (tauF p E T N v i).1 (tauF p E T N v i).2).localField i.N₁ p.q x.2) =
      (launchOf .bare (tauF p E T N v i).1 (tauF p E T N v i).2).segment i.N₁ x.1 ∧
    (launchOf .bare (tauF p E T N v i).1 (tauF p E T N v i).2).localField i.N₁ p.q x.2 ∈ Vn p.q i.N₁.middle.inside

theorem ae_bgood (hq : flowing p.q) (hN : N.valid) {G : Fld N.middle.inside → Curve} (hG : atOpening N p.q (Word.adjacent 0 0) G) :
    ∀ᵐ x ∂paired p.q Word.bare, BGood p E T N v G x := by
  have h1 := hG.2
  rw [adj_paired hq] at h1
  have h2 : ∀ᵐ x ∂paired p.q Word.bare, ∀ i : Chx, i.Ok → (∃ y, TauAt p E T N v i y) →
    rdr p.q i.N₁ ((launchOf .bare (tauF p E T N v i).1 (tauF p E T N v i).2).localField i.N₁ p.q x.2) =
      (launchOf .bare (tauF p E T N v i).1 (tauF p E T N v i).2).segment i.N₁ x.1 ∧
    (launchOf .bare (tauF p E T N v i).1 (tauF p E T N v i).2).localField i.N₁ p.q x.2 ∈ Vn p.q i.N₁.middle.inside := by
    refine (ae_ball_iff countable_ok).2 fun i (hi : i.Ok) => ?_
    by_cases he : ∃ y, TauAt p E T N v i y
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, h6, h7, -⟩ := Classical.epsilon_spec he
      have hc : IsCompact (closure (points i.N₁.outer.inside)) := N4_1.isCompact_closure_cap hi.valid₁.2.2.1
      obtain ⟨r, hr⟩ := (hc.image_of_continuousOn (Complex.continuous_re.comp_continuousOn h6.cont)).isBounded.exists_norm_le
      have hV : (tauF p E T N v i).1 '' H ⊆ H := by
        rintro _ ⟨z, hz, rfl⟩; exact N4_1.inside_le_hWin hN.2.1 (h7 hz)
      filter_upwards [inlay_good hq h6 hi.valid₁ hV ready_bare (r := |r| + 1) ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩ fun x hx => by
        have := hr _ ⟨(x : ℂ), N37_3.mem_closure_points hi.valid₁.2.2.1 hx, rfl⟩
        rw [Real.norm_eq_abs] at this
        exact (this.trans (le_abs_self r)).trans_lt (lt_add_one _)] with x hx _ using hx
    · exact ae_of_all _ fun x h => absurd h he
  filter_upwards [ae_core hq, h1, h2] with x k1 k2 k3 using ⟨k1, k2, k3⟩

variable {U C : Window} {a q : Ray} {J : Measure (MaxPair U)} {n : ℕ} {S : PrefixStop} {𝒢 : HField → Curve}

/-- **The ray after a free tip in a view.** -/
theorem end_one (h : Fib p U a J) (hq : flowing p.q) (hρ : -2 < p.ρ) {y : MaxPair U} (hg : TGd U y.1) (hr : N25_1Fin.Rg p U y.1) (hb : Vb U y.1)
    (hm : ∃ e, Mate U y.1 T e) (hC : Face U a C) (hT : T ∈ Ray.inFace U y.1 C) (hf : atFreeTip C (Bt U C y.1 T))
    (hv : v.atTip (Rm C (Bt U C y.1 T)) (Bt U C y.1 T)) (hN : N.valid) (hNI : N.outer.flat ⊆ v.I) (hn : T < Ray.endTime U y.1 n)
    (hV : (y.1 n).trace T ⊆ points (exhauster U n)) (hM : MapsTo (localCoord v.f) (points N.middle.inside) (points (exhauster U n)))
    (hE : (y.1 n).absolute T = E)
    (hP : ∀ i, IdxAt p U C a y.1 n T i → ∃ a' k t, Ptn p 𝒢 i (y.1 n) y.2 T (Ray.endTime U y.1 n) a' k t)
    {φ : ℝ} {L : ℂ → ℂ} {α : ℂ → ℝ} (hL : v.lifts L α) {G : Fld N.middle.inside → Curve} {x : Curve × HField} (hx : BGood p E T N v G x)
    (hk : restrictField N.middle.inside (v.field p φ L α (restrictField C y.2)) = restrictField N.middle.inside x.2) :
    (Bt U C y.1 T).join ((G (restrictField N.middle.inside (v.field p φ L α (restrictField C y.2)))).map v.f) ∈ (resp U y.1 C).initial := by
  have hfi := hg.fine
  obtain ⟨i, hi, hτ⟩ := geo_idx h hq hρ hg hr hb hm hC hT hf hv hN hNI hx.core hn hV hM
  obtain ⟨a', k, t, P⟩ := hP i hi
  obtain ⟨T', hT', σ, hσ⟩ := P.clock
  have hK := N24_3Fin.hull_trace (hfi.walks.geo n) (hi.lt.trans hn).le
  have hχd := hi.fit.χ_diff hi.ok hK
  have hχi := hi.fit.χ_inj hi.ok hK
  obtain ⟨τ, β, t1, t2, t3, t4, t5, t6⟩ := hτ a' t P.rgl (hσ.goes hi.lt)
  have hTa : TauAt p E T N v i (τ, β) := ⟨y.1 n, T', a', t, σ, hE, hi.lt, P.rgl, hσ, hχi, t1, t2, t3⟩
  have hF : TauAt p E T N v i (tauF p E T N v i) := Classical.epsilon_spec ⟨_, hTa⟩
  obtain ⟨heq, heH⟩ := tau_unique hi.ok hv.1 hN hTa hF
  obtain ⟨-, -, -, -, -, -, -, -, -, -, u1, u2, -⟩ := id hF
  obtain ⟨g1, g2⟩ := hx.inl i hi.ok ⟨_, hTa⟩
  set τ' := (tauF p E T N v i).1 with hτ'
  set β' := (tauF p E T N v i).2 with hβ'
  have hA := atRay_of p hg hb hm (face_zero h hC) hT hf hn hv
  have hpos : ∀ u ≤ T', posAt U y.1 u = (y.1 n).η u := fun u hu => pos_stage hfi hT' hu
  have hMH : points N.middle.inside ⊆ H := N4_1.inside_le_hWin hN.2.1
  have he' : ∀ z ∈ H, localCoord v.f (τ' z) = i.χ p.ρ (y.1 n) (a'.unzip t z) := fun z hz => by rw [← t3 z hz, ← heH hz]
  have h₁ := hi.ok.h₁
  have h₂ := hi.ok.h₂
  have h₃ := hi.ok.h₃
  have hin : kcap i.h i.a₁ ∪ Complex.ofReal '' Ioo (-(i.a₁ : ℝ)) i.a₁ ⊆ closure (points i.N₁.outer.inside) := by
    rintro z (hz | ⟨x, hx, rfl⟩)
    · refine subset_closure ?_
      have h4 := hi.ok.valid₁.2.2.2.1.2.2.1
      have h5 := hi.ok.valid₁.2.2.2.2.2.2.1
      have h6 : z ∈ points i.N₁.inner.inside := by
        show z ∈ points (kc i.h i.a₁).inside
        rw [kc_pts hi.ok.hh h₁]; exact hz
      obtain ⟨w, hw, e⟩ := h5 (h4 ⟨z, h6, rfl⟩)
      rwa [← OnePoint.coe_injective e]
    · refine N37_3.mem_closure_points hi.ok.valid₁.2.2.1 ?_
      show x ∈ Icc (-(i.a₃ : ℝ)) i.a₃
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsub : value '' (x.1.through N.inner.edge.trace).trace ⊆ τ' '' (kcap i.h i.a₁ ∪ Complex.ofReal '' Ioo (-(i.a₁ : ℝ)) i.a₁) := by
    refine t4.trans ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hz, (heq (hin hz)).symm⟩
  -- the two fields
  have h0 : ∀ z ∈ H, i.χ p.ρ (y.1 n) z ≠ 0 := fun z hz h0 => N24_3Fin.Hull.ext_disjoint (hi.fit.χ_ext hi.ok hK hz) (h0 ▸ hK.zero)
  obtain ⟨Λ, γ, hbr⟩ := exists_brs hχd hχi h0
  have hχU : MapsTo (i.χ p.ρ (y.1 n)) H (points U) := fun z hz => by
    rw [← hfi.cover]; exact mem_iUnion.2 ⟨n, hi.fit.maps z (Or.inl hz)⟩
  have hu : MapsTo (a'.unzip t) (points i.N₁.middle.inside) (points i.N₀.middle.inside) := fun z hz => by
    have hz' : z ∈ points (kc i.h i.a₂).inside := hz
    show _ ∈ points (kc i.h i.a₃).inside
    rw [kc_pts hi.ok.hh (h₁.trans h₂)] at hz'
    rw [kc_pts hi.ok.hh ((h₁.trans h₂).trans h₃)]
    exact t6 z hz'
  obtain ⟨d1, d2, d3⟩ := P.fresh
  obtain ⟨d4, d5⟩ := d3 i hi.ok
  have hfm := field_match P.rgl hi.ok hbr hχd hχi hχU hu (P.read Λ γ hbr) (rm_le C _) hC.le hv.1 hL hN u1 u2 he' hk d4 g2
  have hseg : (𝒢 (a'.active p.q k t)).through i.N₁.inner.edge.trace = (launchOf .bare τ' β').segment i.N₁ x.1 := by rw [← g1, hfm, d5]
  obtain ⟨T₂, hT₂, h7⟩ := endPath p.q p.ρ v _ N i (y.1 n) T T' a' t σ x.1 (𝒢 (a'.active p.q k t)) τ' β' hv.1 hN hNI hi.ok hi.lt P.rgl hσ hχi
    ((hfi.walks.geo n).2.2.1.mono (Iic_subset_Iic.2 hT')) hA.tip hA.inj hx.core.simple hx.core.chord d1 d2 P.path u1 u2 he' hsub t5 hseg
  -- the end point is in the face
  rw [hk, hx.read, h7]
  obtain ⟨-, -, -, w1, -, w, hw, hwf⟩ := core_set hx.core hN
  have hcont : ContinuousOn (fun x : ℝ => pt ((y.1 n).η (T + (T₂ - T) * x))) (Icc 0 1) := by
    refine (mid_cont hfi (s := T) (v := T₂) ⟨n, hT₂.2.trans hT'⟩ hT₂.1.le).congr fun x hx => ?_
    unfold midF
    rw [hpos _ (by nlinarith [hx.2, hT₂.1, hT₂.2])]
  have h8 : pt ((y.1 n).η T₂) = pt (localCoord v.f w) := by
    have e1 := finish_ofFun hcont
    simp only [mul_one, add_sub_cancel] at e1
    rw [← e1, ← h7, ← (view_at hv.1 hw).1, ← hwf]
    refine finish_ofFun (hv.1.2.2.2.2.2.1.comp (N5_2Fin.continuousOn_run _) fun r hr' => ?_)
    have e2 : (x.1.through N.inner.edge.trace).run r ∈ (x.1.through N.inner.edge.trace).trace := ⟨r, hr', rfl⟩
    have e3 : (x.1.through N.inner.edge.trace).run r ≠ pole := fun h => hN.1.2.2.2.2.2.2.2
      (h ▸ N37_3.through_trace_subset hN.1 hx.core.chord.1 hx.core.chord.2.2 e2)
    have e4 := w1 ⟨_, e2, rfl⟩
    rw [← N11_1FinGeo.pt_value e3]
    rcases e4 with e4 | e4
    · exact Or.inr ⟨0, hv.1.2.2.2.1, by rw [e4]; rfl⟩
    · exact Or.inl ⟨_, e4, rfl⟩
  have hT₂C : T₂ ∈ Ray.inFace U y.1 C := mem_inFace.2 ⟨⟨n, hT₂.2.trans hT'⟩, by
    rw [hpos T₂ hT₂.2, OnePoint.coe_injective h8]
    exact (rm_le C _) (hv.1.1 (view_at hv.1 hw).2)⟩
  have h9 := cut_join hfi hT₂C.1 hT₂.1 (o := entry U y.1 C) fun s hs => (entry_lt hfi hT s hs).le
  have h10 : (Curve.ofFun fun x => pt ((y.1 n).η (T + (T₂ - T) * x))) = Curve.ofFun fun x => pt (posAt U y.1 (T + (T₂ - T) * x)) :=
    N5_2.ofFun_congr fun x hx => by rw [hpos _ (by nlinarith [hx.2, hT₂.1, hT₂.2])]
  rw [h10]
  show (Ray.betweenCuts U y.1 (entry U y.1 C) T).join _ ∈ _
  rw [h9]
  exact init_of hfi hT₂C

end IGBlueprint.Lib.N37_4Fin
