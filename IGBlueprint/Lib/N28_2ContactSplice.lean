import IGBlueprint.Lib.N28_2ContactDefs

/-! Node 28.2, `contact_step`: equal recorded segments carry the ride of the second strand past
the contact. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_2
open IGBlueprint.Lib.N34_4
open IGBlueprint.Lib.N27_5 (Lab Draw diskLaw0)

/-! ## The splice -/

theorem carries_pos {C : GateChart} {k : ℝ} {a v : Passage} {s u : ℝ}
    (h : C.carries k a s v u) :
    v.gateArc u ∧ v.pos u ∈ points C.cap ∧ C.map (v.pos u) = a.pos s := by
  obtain ⟨h1, I, hI, -, τ, h2, -, -, -, h3, -⟩ := h
  have h4 := h3 s (mem_of_mem_nhds hI)
  rw [h2] at h4
  exact ⟨h1, h4⟩

/-- Equal pieces, both of them injective, give a correspondence. -/
theorem corr_of_piece_inj {a b : Passage} {s u t w : ℝ} (hsu : s < u) (htw : t < w)
    (ha : ContinuousOn a.pos (Icc s u)) (hi : InjOn a.pos (Icc s u))
    (hb : ContinuousOn b.pos (Icc t w)) (hj : InjOn b.pos (Icc t w))
    (h : a.piece s u = b.piece t w) : ∃ φ, N27_3.Corr a b s u t w φ := by
  obtain ⟨p, hp, hpa⟩ := N27_3.piece_eq_ofRaw hsu.le ha
  obtain ⟨q, hq, hqb⟩ := N27_3.piece_eq_ofRaw htw.le hb
  rw [hpa, hqb] at h
  have hpi : Function.Injective p := fun x y hxy => by
    rw [hp, hp] at hxy
    exact (N27_3.seg_strictMono hsu).injective
      (hi (N27_3.seg_mem hsu.le x) (N27_3.seg_mem hsu.le y) (OnePoint.coe_injective hxy))
  have hqi : Function.Injective q := fun x y hxy => by
    rw [hq, hq] at hxy
    exact (N27_3.seg_strictMono htw).injective
      (hj (N27_3.seg_mem htw.le x) (N27_3.seg_mem htw.le y) (OnePoint.coe_injective hxy))
  obtain ⟨g, hg, hgs, hg0, hgq⟩ := N27_1.Q025.Half.exists_strictMono_of_matchCost
    (IGBlueprint.Lib.matchCost_eq_zero_of_ofRaw_eq h) hpi
    (fun c d hcd hc => hcd.ne' (hqi (hc d ⟨hcd.le, le_rfl⟩)))
  let G : unitInterval ≃o unitInterval := hg.orderIsoOfSurjective g hgs
  have hG : ∀ y, G y = g y := fun y => rfl
  have hG0 : G.symm 0 = 0 := by rw [G.symm_apply_eq, hG, hg0]
  have hG1 : G.symm 1 = 1 := by
    rw [G.symm_apply_eq, hG]
    obtain ⟨y, hy⟩ := hgs 1
    exact le_antisymm (hy.symm.trans_le (hg.monotone (show y ≤ 1 from y.2.2))) (g 1).2.2
  let φ : ℝ → ℝ := fun x => N27_3.seg t w (G.symm (N27_3.unit s u x))
  have hus : N27_3.unit s u s = 0 := by
    have h1 : N27_3.seg s u 0 = s := by simp [N27_3.seg]
    simpa only [h1] using N27_3.unit_seg hsu 0
  have huu : N27_3.unit s u u = 1 := by
    have h1 : N27_3.seg s u 1 = u := by simp [N27_3.seg]
    simpa only [h1] using N27_3.unit_seg hsu 1
  have h0 : φ s = t := by
    show N27_3.seg t w (G.symm (N27_3.unit s u s)) = t
    rw [hus, hG0]; simp [N27_3.seg]
  have h1 : φ u = w := by
    show N27_3.seg t w (G.symm (N27_3.unit s u u)) = w
    rw [huu, hG1]; simp [N27_3.seg]
  have hcont : Continuous φ :=
    (N27_3.continuous_seg t w).comp (G.symm.continuous.comp (N27_3.continuous_unit s u))
  refine ⟨φ, ?_, hcont.continuousOn, h0, h1, ?_, ?_⟩
  · intro x hx y hy hxy
    refine N27_3.seg_strictMono htw (G.symm.strictMono ?_)
    have : N27_3.seg s u (N27_3.unit s u x) < N27_3.seg s u (N27_3.unit s u y) := by
      rwa [N27_3.seg_unit hsu hx, N27_3.seg_unit hsu hy]
    exact (N27_3.seg_strictMono hsu).lt_iff_lt.1 this
  · have := intermediate_value_Icc hsu.le hcont.continuousOn
    rwa [h0, h1] at this
  · intro x hx
    have h2 : g (G.symm (N27_3.unit s u x)) = N27_3.unit s u x := by
      rw [← hG, G.apply_symm_apply]
    have h3 := hgq (G.symm (N27_3.unit s u x))
    rw [hq, hp, h2, N27_3.seg_unit hsu hx] at h3
    exact (OnePoint.coe_injective h3).symm

/-- The recorded segment is a piece of the passage read in the chart. -/
theorem segment_eq_piece (R : RecordCap) (b : Passage) :
    R.segment b = (capRead R b).piece R.incoming R.finish := by
  unfold RecordCap.segment Passage.piece capRead
  congr 1
  funext t
  simp only [mul_comm]

/-- The inverse of an injective chart on a compact set is continuous. -/
theorem inv_cont {K : Set ℂ} (hK : IsCompact K) {g j : ℂ → ℂ} (hg : ContinuousOn g K)
    (hi : InjOn g K) (hj : ∀ w ∈ g '' K, j w ∈ K ∧ g (j w) = w) : ContinuousOn j (g '' K) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨g '' (K ∩ t),
    ((hK.inter_right ht).image_of_continuousOn (hg.mono inter_subset_left)).isClosed, ?_⟩
  ext w
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨j w, ⟨(hj w h2).1, h1⟩, (hj w h2).2⟩, h2⟩
  · rintro ⟨⟨z, ⟨hz, hzt⟩, rfl⟩, h2⟩
    have h3 : j (g z) = z := hi (hj _ h2).1 hz (hj _ h2).2
    exact ⟨show j (g z) ∈ t from h3.symm ▸ hzt, h2⟩

theorem sector_inv {V : Sector} (hr : V.r = 2) {w : ℂ}
    (hw : w ∈ V.f '' closure (halfDisk 2)) :
    V.inv w ∈ closure (halfDisk 2) ∧ V.f (V.inv w) = w := by
  obtain ⟨z, hz, hzw⟩ := hw
  rw [← hr] at hz ⊢
  exact Classical.epsilon_spec (p := fun z => z ∈ closure (halfDisk V.r) ∧ V.f z = w) ⟨z, hz, hzw⟩

/-- Equal recorded segments give a correspondence of the two passages in the chart. -/
theorem segment_corr {R R' : RecordCap} {B b : Passage} (hr : R.chart.r = 2)
    (hr' : R'.chart.r = 2) (hg : ContinuousOn R.chart.f (closure (halfDisk 2)))
    (hi : InjOn R.chart.f (closure (halfDisk 2)))
    (hg' : ContinuousOn R'.chart.f (closure (halfDisk 2)))
    (hi' : InjOn R'.chart.f (closure (halfDisk 2)))
    (h : R.incoming < R.finish) (h' : R'.incoming < R'.finish)
    (hb : ContinuousOn b.pos (Icc R.incoming R.finish))
    (hbi : InjOn b.pos (Icc R.incoming R.finish))
    (hB : ContinuousOn B.pos (Icc R'.incoming R'.finish))
    (hBi : InjOn B.pos (Icc R'.incoming R'.finish))
    (hm : MapsTo b.pos (Icc R.incoming R.finish) (R.chart.f '' closure (halfDisk 2)))
    (hm' : MapsTo B.pos (Icc R'.incoming R'.finish) (R'.chart.f '' closure (halfDisk 2)))
    (heq : R'.segment B = R.segment b) :
    ∃ φ, N27_3.Corr (capRead R' B) (capRead R b) R'.incoming R'.finish
      R.incoming R.finish φ := by
  have hK : IsCompact (closure (halfDisk 2)) :=
    (Metric.isBounded_ball.subset inter_subset_right).isCompact_closure
  have key : ∀ (T : RecordCap) (c : Passage), T.chart.r = 2 →
      ContinuousOn T.chart.f (closure (halfDisk 2)) → InjOn T.chart.f (closure (halfDisk 2)) →
      ContinuousOn c.pos (Icc T.incoming T.finish) → InjOn c.pos (Icc T.incoming T.finish) →
      MapsTo c.pos (Icc T.incoming T.finish) (T.chart.f '' closure (halfDisk 2)) →
      ContinuousOn (capRead T c).pos (Icc T.incoming T.finish) ∧
        InjOn (capRead T c).pos (Icc T.incoming T.finish) := by
    intro T c h1 h2 h3 h4 h5 h6
    refine ⟨(inv_cont hK h2 h3 fun w hw => sector_inv h1 hw).comp h4 h6, fun x hx y hy hxy => ?_⟩
    refine h5 hx hy ?_
    rw [← (sector_inv h1 (h6 hx)).2, ← (sector_inv h1 (h6 hy)).2]
    exact congrArg T.chart.f hxy
  obtain ⟨c1, c2⟩ := key R b hr hg hi hb hbi hm
  obtain ⟨d1, d2⟩ := key R' B hr' hg' hi' hB hBi hm'
  rw [segment_eq_piece, segment_eq_piece] at heq
  exact corr_of_piece_inj h' h d1 d2 c1 c2 heq

/-- A boundary passage is continuous wherever it lies in the half plane. -/
theorem continuousAt_bp {k θ : ℝ} {c : Curve} {x : ℝ}
    (h : (boundaryPassage k θ c).pos x ∈ H) : ContinuousAt (boundaryPassage k θ c).pos x := by
  have h1 : c.run x ≠ pole := by
    intro h2
    have h3 : (boundaryPassage k θ c).pos x = 0 := by
      show value (c.run x) = 0
      rw [h2]; rfl
    rw [h3] at h
    exact lt_irrefl (0 : ℝ) h
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 h1
  have h4 : ContinuousAt value (c.run x) := by
    rw [← hz]; exact N1_1.continuousAt_value z
  exact h4.comp (N17_2Window.continuous_run c).continuousAt

/-- The reading of the segment carries the ride of the second strand past the contact. -/
theorem splice_of {F : Frame} {p : Seed} {x : PlanePair p} {y : Draw} {t : ℝ}
    (hx : PlaneReg p x) (hreg : F.Regular p y) {K : ContactData F p x y t} {f : Fld F.V}
    {P : HelperPacket K f} {u v r r' : ℝ} {R : RecordCap} {M Q : Set ℂ} {q : ℂ → ℂ}
    {R' : RecordCap} {κ : ℝ} (hcap : capData P.C P.e P.a P.b P.s P.t' u v r' R M Q q)
    (hP : Pushed P u r R M Q q R' κ) (heq : R'.segment K.B = R.segment P.b) :
    ∃ s' > K.s, ∃ f', Rides K.B K.b₁ p.q K.b s' f' := by
  obtain ⟨⟨hval, hcov, -, -⟩, -, hMC, -, -, -, -, hqf, hqc, hqi, -, hqm, -⟩ := hcap
  obtain ⟨⟨⟨-, hinc, hfinS, hcov', -, hr', -, -, hun', hfi'⟩, -⟩, -, -, hf', -, -⟩ := hP
  obtain ⟨hr, -, -, hbf, hin, -, -, -, -, hun, hfi⟩ := hval
  have h24 : closure (halfDisk 2) ⊆ closure (halfDisk 4) :=
    closure_mono (N26_2.halfDisk_mono (by norm_num))
  -- the two charts on the closed half disk
  have hgc : ContinuousOn R.chart.f (closure (halfDisk 2)) :=
    (hqc.mono h24).congr fun z hz => (hqf hz).symm
  have hgi : InjOn R.chart.f (closure (halfDisk 2)) := (hqi.mono h24).congr hqf
  have hgm : MapsTo R.chart.f (closure (halfDisk 2)) (points P.C.cap) := fun z hz => by
    rw [← hqf hz]; exact hMC (interior_subset (hqm (h24 hz)))
  obtain ⟨-, -, hCd, hCi, -⟩ := P.good
  have hgc' : ContinuousOn R'.chart.f (closure (halfDisk 2)) :=
    (hCd.continuousOn.comp hgc hgm).congr hf'
  have hgi' : InjOn R'.chart.f (closure (halfDisk 2)) := (hCi.comp hgi hgm).congr hf'.symm
  -- both passages stay in the closed half disk up to their finish
  have hun2 : closure H ∩ Metric.ball (0 : ℂ) 1 ⊆ closure (halfDisk 2) :=
    N27_4.closure_H_inter_ball_subset.trans (closure_mono (N26_2.halfDisk_mono one_le_two))
  have hci2 : closure H ∩ circle ⊆ closure (halfDisk 2) := fun z hz =>
    N27_4.closure_H_inter_ball_subset ⟨hz.1, by
      rw [Metric.mem_ball, Metric.mem_sphere.1 hz.2]; norm_num⟩
  have hm : MapsTo P.b.pos (Icc R.incoming R.finish) (R.chart.f '' closure (halfDisk 2)) := by
    intro z hz
    rcases hz.2.eq_or_lt with h | h
    · rw [h]; exact image_mono hci2 hfi
    · exact image_mono hun2 (hun z ⟨hz.1, h⟩)
  have hm' : MapsTo K.B.pos (Icc R'.incoming R'.finish)
      (R'.chart.f '' closure (halfDisk 2)) := by
    intro z hz
    rcases hz.2.eq_or_lt with h | h
    · rw [h]; exact image_mono hci2 hfi'
    · exact image_mono hun2 (hun' z ⟨hz.1, h⟩)
  have hbi : InjOn P.b.pos (Icc R.incoming R.finish) :=
    hbf.2.2.1.mono (Icc_subset_Icc_left hin.1.le)
  have hbc : ContinuousOn P.b.pos (Icc R.incoming R.finish) := fun z hz =>
    (continuousAt_bp (hbf.2.2.2 ⟨hin.1.trans_le hz.1, hz.2⟩)).continuousWithinAt
  have hBpos : K.B.pos = x.1.η := (hx.strand K.i (F.m 1)).2.1
  have hBc : ContinuousOn K.B.pos (Icc R'.incoming R'.finish) := by
    rw [hBpos]; exact hx.cont.continuousOn
  have hBi : InjOn K.B.pos (Icc R'.incoming R'.finish) := by
    rw [hBpos]; exact K.inj.mono (Icc_subset_Icc hinc.1 hfinS.le)
  have hlt' : R'.incoming < R'.finish := hcov'.2.1.1.trans_lt hcov'.2.1.2
  obtain ⟨h, hh⟩ := segment_corr hr hr' hgc hgi hgc' hgi' hin.2 hlt' hbc hbi hBc hBi hm hm' heq
  have hhm := hh.maps hlt'.le
  -- the second strand read by the helper in the plane
  let bC : Passage := { P.b with pos := fun z => P.C.map (P.b.pos z) }
  have h1 : N27_3.Corr K.B bC R'.incoming R'.finish R.incoming R.finish h := by
    refine ⟨hh.mono, hh.cont, hh.left, hh.right, hh.onto, fun z hz => ?_⟩
    have e1 : R'.chart.inv (K.B.pos z) = R.chart.inv (P.b.pos (h z)) := hh.pos z hz
    obtain ⟨i1, i2⟩ := sector_inv hr' (hm' hz)
    have j2 := (sector_inv hr (hm (hhm hz))).2
    calc K.B.pos z = R'.chart.f (R'.chart.inv (K.B.pos z)) := i2.symm
      _ = P.C.map (R.chart.f (R'.chart.inv (K.B.pos z))) := hf' i1
      _ = P.C.map (P.b.pos (h z)) := by rw [e1, j2]
  have hs' : K.s ∈ Icc R'.incoming R'.finish := ⟨hcov'.2.1.1, hcov'.2.1.2.le⟩
  have ht' : P.t' ∈ Icc R.incoming R.finish := ⟨hcov.2.1.1, hcov.2.1.2.le⟩
  have hbs := K.ride₁.2.2.2.2.1 _ K.s_mem'
  have hst : h K.s = P.t' := by
    obtain ⟨-, b2, b3⟩ := carries_pos (P.fol₁.2.2 _ P.mem₁)
    have e1 : K.B.pos K.s = P.C.map (P.b.pos (h K.s)) := h1.pos _ hs'
    have hmem : P.b.pos (h K.s) ∈ points P.C.cap := by
      obtain ⟨z, hz, hz'⟩ := hm (hhm hs')
      rw [← hz']; exact hgm hz
    exact hbi (hhm hs') ht' (hCi hmem b2 (e1.symm.trans (hbs.2.2.symm.trans b3.symm)))
  -- a short time after the contact on the row
  have hy := P.mem₁
  obtain ⟨δ, hδ, hfr⟩ := N27_5.fresh_near (hreg K.i₁).1 hbs.2.1
  obtain ⟨y₂, hy2, hy2n, hy2d⟩ : ∃ y₂, K.f₁ K.s < y₂ ∧ y₂ < P.n ∧ y₂ ≤ K.f₁ K.s + δ :=
    ⟨min ((K.f₁ K.s + P.n) / 2) (K.f₁ K.s + δ), lt_min (by linarith [hy.2]) (by linarith),
      (min_le_left _ _).trans_lt (by linarith [hy.2]), min_le_right _ _⟩
  have hsub2 : Icc (K.f₁ K.s) y₂ ⊆ Ioo P.m P.n := fun z hz =>
    ⟨hy.1.trans_le hz.1, hz.2.trans_lt hy2n⟩
  obtain ⟨y₁, hy1, hψ1⟩ := near_right (m := R.finish) hy2 (P.fol₁.2.1.mono hsub2) hcov.2.1.2
  have hsub1 : Icc (K.f₁ K.s) y₁ ⊆ Ioo P.m P.n := (Icc_subset_Icc_right hy1.2).trans hsub2
  have h2 : N27_3.Corr K.b₁ bC (K.f₁ K.s) y₁ P.t' (P.ψ y₁) P.ψ :=
    ⟨P.fol₁.1.mono hsub1, P.fol₁.2.1.mono hsub1, rfl, rfl,
      intermediate_value_Icc hy1.1.le (P.fol₁.2.1.mono hsub1),
      fun z hz => (carries_pos (P.fol₁.2.2 _ (hsub1 hz))).2.2.symm⟩
  have hψlt : P.t' < P.ψ y₁ := P.fol₁.1 hy (hsub1 (right_mem_Icc.2 hy1.1.le)) hy1.1
  obtain ⟨χ, hχ, -, hχ2⟩ := corr_symm hlt'.le h1
  have hχs : χ P.t' = K.s := by
    have h3 := hχ2 _ hs'
    rwa [hst] at h3
  have h3 := corr_trans hy1.1.le h2 (corr_sub hχ ht'.1 hψlt.le hψ1.le)
  have hss : K.s < χ (P.ψ y₁) :=
    hχs.symm.trans_lt (hχ.mono ht' ⟨ht'.1.trans hψlt.le, hψ1.le⟩ hψlt)
  obtain ⟨η, hη, -, -⟩ := corr_symm hy1.1.le h3
  rw [hχs] at hη
  have hall := K.ride₁.corr.append hη K.ride₁.1.le hss.le
  have hbs2 : K.b < χ (P.ψ y₁) := K.ride₁.1.trans hss
  have hfresh : ∀ z ∈ Icc (K.f₁ K.b) y₁, K.b₁.fresh z := by
    intro z hz
    rcases le_total z (K.f₁ K.s) with h4 | h4
    · obtain ⟨w, hw, rfl⟩ := K.ride₁.corr.onto ⟨hz.1, h4⟩
      exact (K.ride₁.2.2.2.2.1 w hw).2.1
    · exact (hfr z ⟨by linarith, by linarith [hz.2, hy1.2]⟩).2
  refine ⟨_, hss, _, rides_of_corr hbs2 ?_ (fun z _ => (hx.strand K.i (F.m 1)).2.2 z) hall
    hfresh ⟨le_rfl, hbs2.le⟩ ?_⟩
  · rw [(hx.strand K.i (F.m 1)).1]; exact subset_univ _
  unfold N27_3.Good
  filter_upwards [K.ride₁.2.2.2.2.2 K.b ⟨le_rfl, K.ride₁.1.le⟩, below_pair K.ride₁.1]
    with z hz h5 h6 h7 h8
  have h9 := hz ⟨h6.1, h5.1.le⟩ ⟨h7.1, h5.2.le⟩ h8
  simp only [h5.1.le, h5.2.le, ↓reduceIte]
  exact h9

/-- Equal unit segments of the two records prolong the ride. -/
theorem splice {p : Seed} (hp : p.good) (hk : p.q < 4) {F : Frame} {τ : PlaneRay → ℝ} :
    ∀ᵐ x ∂entrance p, ∀ y, F.Regular p y →
    ∀ (K : ContactData F p x y (τ x.1)) (f : Fld F.V) (P : HelperPacket K f)
      (u v r r' : ℝ) (R : RecordCap) (M Q : Set ℂ) (q : ℂ → ℂ) (R' : RecordCap) (κ : ℝ),
      capData P.C P.e P.a P.b P.s P.t' u v r' R M Q q → Pushed P u r R M Q q R' κ →
      R'.segment K.B = R.segment P.b →
      ∃ s' > K.s, ∃ f', Rides K.B K.b₁ p.q K.b s' f' := by
  filter_upwards [plane_reg hp hk] with x hx y hreg K f P u v r r' R M Q q R' κ hcap hP heq
  exact splice_of hx hreg hcap hP heq

end IGBlueprint.Lib.N28_2
