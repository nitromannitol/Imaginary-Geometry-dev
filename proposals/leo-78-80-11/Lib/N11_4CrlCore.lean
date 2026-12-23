import IGBlueprint.Lib.N11_4CrlBox
import IGBlueprint.Lib.N11_4CrlDep
import IGBlueprint.Lib.S2_N11_4ProtectedStroke
import IGBlueprint.Lib.S2_N11_4ProtectedDepart
import IGBlueprint.Lib.N37_3Opening

/-! # 11.4, crossing lift: one junction

`lift_core`: at the lower end, for one junction whose labels are used and whose flanks are the two
shields, almost every crossing of the redrawn departure is the
crossing of a protected departure from a given set of full measure. The departure statement is used
twice, at the shapes `free` and `redraw`; the box is the same. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.R11w.Crl
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Protected
open IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.Lib.N11_4Gate

theorem redrawWeight_gt {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid) (s : Side) :
    -2 < p.redrawWeight k s := by
  unfold Profile.redrawWeight
  split_ifs with h
  · unfold avoid
    linarith [hk.1]
  · exact hp.2 fun e => h (Or.inl e)

theorem between_good {a b : ℝ} (ha : -2 < a) (hb : -2 < b) {S : Shields} (hS : usable S) :
    (between a b S).good := by
  have B := N13_1Fin.btw_of_usable hS
  exact ⟨N37_3.adjacent_ready ha hb, (B.emb.strip B.zero).1.1, B.emb.up.image_subset⟩

theorem launch_far {F : BoxData} {N : ℕ} {H : ℝ} (hF : N11_4R.boxValid F N H) (hI : Inner F) :
    F.fixed.launch ∉ F.box.w := by
  obtain ⟨r, hr, hl, -⟩ := hI.fixed
  refine launch_notMem_w hF.1 ⟨⟨r, 0⟩, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, hl.symm⟩
  · show (-4:ℝ) ≤ r; linarith [hr.1]
  · show r ≤ 5; linarith [hr.2]
  · show |(0:ℝ)| ≤ 4; norm_num
  · show (2:ℝ) < r; linarith [hr.1]

/-- An inactive shield runs along the wall in the window of the end. -/
theorem idle_shield {p : Profile} {R : ℝ} {w : Walks} (h : w.uninterrupted p .bottom R) {t : Side}
    (h0 : End.wallValue .bottom (p.wall t) = 0) :
    (walkArc w t false).trace ∩ End.near .bottom R ⊆ closure t.physicalRay := by
  obtain ⟨-, h2, h3, -⟩ := h t
  rintro z ⟨hz, hR⟩
  exact (h2 h0.le).1 ⟨trace_visits (h3 h0) ⟨hz, hR⟩, hR⟩

theorem lift_core (hdep : DepartureStmt) {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid)
    {J : Junction} (hJ : J.OK) (hbot : J.e = .bottom) (hJp : J.p = p)
    (hU : ∃ c, Uses (J.A.mid J.i) J.e c) {D : ℝ} (hD : 0 ≤ D) (hclear : p.clearEnds (D - 40 * J.L))
    {S : Shields} (hS : usable S)
    (used : ∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c)
    (hflank : fr k J (between (p.redrawWeight k .left) (p.redrawWeight k .right) S) D ≠ 0 →
      ∀ t : Side, J.flankOK (J.flank .redraw t) t D (h₀ J D) (t.select S.1 S.2))
    {G : Set Curve} (hG : ∀ᵐ u ∂fr k J (base k p) D, u ∈ G) :
    ∀ᵐ u' ∂fr k J (between (p.redrawWeight k .left) (p.redrawWeight k .right) S) D,
      ∃ u ∈ G, (box₀ J).box.crossing u = (box₀ J).box.crossing u' := by
  set d := between (p.redrawWeight k .left) (p.redrawWeight k .right) S with hd
  set F := box₀ J with hFdef
  have hgood : d.good := between_good (redrawWeight_gt hk hp _) (redrawWeight_gt hk hp _) hS
  -- the protected departure
  obtain ⟨-, hleg, hfree⟩ := depart_ok hp hk
  have r1 : ∀ s, -2 < (p.protectedWord k).cum s 0 := fun s => hleg.2 s 0 le_rfl
  obtain ⟨N₁, B₁, δ₁, H₁, hB₁, hδ₁, hH₁, hF₁, h₁⟩ := hdep J hJ .free trivial hU _ r1 _ _
  obtain ⟨A₁, dep₁, eA₁, -, route⟩ := h₁ _ (hfree J hJ hbot hJp D hD hclear)
  have hI : Inner F := hJ.models.midInner J.i
  -- the redrawn departure, if it has a front at all
  by_cases hfr : fr k J d D = 0
  · rw [hfr]
    simp
  have h0 : (dz J d D).law k F.startEvent ≠ 0 := by
    intro h0
    apply hfr
    show (((dz J d D).law k).restrict F.startEvent).map F.box.toW = 0
    rw [Measure.restrict_eq_zero.2 h0, Measure.map_zero]
  have hmeets : ((dz J d D).region ∩ F.box.area).Nonempty :=
    meets_of_front hk (zoom_good hgood _ _) hI hF₁ h0
  have r2 : ∀ s : Side, -2 < s.select (p.redrawWeight k .left) (p.redrawWeight k .right) := by
    intro s; cases s
    exacts [redrawWeight_gt hk hp _, redrawWeight_gt hk hp _]
  obtain ⟨N₂, B₂, δ₂, H₂, hB₂, hδ₂, hH₂, hF₂, h₂⟩ := hdep J hJ .redraw trivial hU _ r2 1
    (|p.redrawWeight k .left| + |p.redrawWeight k .right|)
  obtain ⟨A₂, dep₂, eA₂, -, -⟩ := h₂ _ (between_ok hbot hS hgood (hflank hfr) hmeets)
  -- the finer tube of the middle
  set X := (J.A.mid J.i).longer with hX
  have nar : Narrower F X (N₁ + X.n) := by
    refine ⟨((hJ.valid.1 J.i).2.2.2.2.2.2 rfl).1, by omega, fun c hc => ?_⟩
    have e1 : F.outer = (J.A.mid J.i).broad := (hJ.models.midBox J.i).outer
    rw [e1]
    exact hJ.models.narrower J.i c hc
  -- the crossings of the set of full measure
  have fin : IsFiniteMeasure (fr k J (base k p) D) := by
    have := N11_3Fin.law_prob hk (zoom_good (depart_ok hp hk).1 J.e (h₀ J D))
    show IsFiniteMeasure (((zoomData J.e (h₀ J D) (base k p)).law k |>.restrict F.startEvent).map F.box.toW)
    infer_instance
  obtain ⟨T, hT, mT, nT⟩ := exists_measurable_superset_of_null (mem_ae_iff.1 hG)
  obtain ⟨Rec, mRec, hRec, hRec0⟩ := fibre_rec (fr k J (base k p) D) (N11_3Fin.meas_crossing hF₁.1)
    (E := Tᶜ) mT.compl
  have null₁ : frontLaw F A₁.before.d k (F.box.crossing ⁻¹' Recᶜ) = 0 := by
    rw [eA₁]
    show fr k J (base k p) D (F.box.crossing ⁻¹' Recᶜ) = 0
    refine measure_mono_null (t := (Tᶜ ∩ F.box.crossing ⁻¹' Recᶜ) ∪ T) (fun u hu => ?_)
      (measure_union_null hRec0 nT)
    by_cases h : u ∈ T
    · exact Or.inr h
    · exact Or.inl ⟨h, hu⟩
  have null₂ := crossing_null hk hδ₁ hB₁ hH₁ hδ₂ hB₂ hH₂ r1 r2
    (boxValid_monoR (Nat.le_add_right N₁ X.n) le_rfl hF₁) hF₂ (launch_far hF₁ hI) nar
    (departureW_mono (Nat.le_add_right N₁ X.n) le_rfl hδ₁ le_rfl le_rfl dep₁) dep₂
    (route rfl used) mRec.compl null₁
  rw [eA₂] at null₂
  have null₃ : fr k J d D (F.box.crossing ⁻¹' Recᶜ) = 0 := null₂
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 null₃] with u' hu'
  obtain ⟨u, hu, e⟩ := hRec _ (not_not.1 hu')
  exact ⟨u, not_not.1 fun h => hu (hT h), e⟩

/-- `lift_core` for two walks whose shields fit the labels of the junction. -/
theorem lift_walks (hdep : DepartureStmt) {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid)
    {J : Junction} (hJ : J.OK) (hbot : J.e = .bottom) (hJp : J.p = p)
    (hU : ∃ c, Uses (J.A.mid J.i) J.e c) {D : ℝ} (hD : 0 ≤ D) (hclear : p.clearEnds (D - 40 * J.L))
    {w : Walks} (hw : w.proper) (hfit : J.A.shieldOK p .bottom J.L J.h (J.deep D) w)
    {G : Set Curve} (hG : ∀ᵐ u ∂fr k J (base k p) D, u ∈ G) :
    ∀ᵐ u' ∂fr k J (between (p.redrawWeight k .left) (p.redrawWeight k .right) (shields w)) D,
      ∃ u ∈ G, (box₀ J).box.crossing u = (box₀ J).box.crossing u' := by
  have arc : ∀ t : Side, walkArc w t false = t.select (shields w).1 (shields w).2 := by
    intro t; cases t <;> rfl
  have fits : ∀ t, J.e.wallValue (J.p.wall t) ≠ 0 →
      (J.A.edge J.h t).fits J.e (J.deep D) false (walkArc w t false) := by
    intro t ht
    have := hfit.2 t (by rw [← hbot, ← hJp]; exact ht)
    rw [hbot]
    exact this
  refine lift_core hdep hk hp hJ hbot hJp hU hD hclear hw.1 (fun s hs => ?_) (fun _ => ?_) hG
  · exact ⟨zoomEnd J.e (J.deep D) (walkArc w s false), half_zoom (hw.2 s false).2 _ _,
      IGBlueprint.Lib.N11_4.simple_zoom (hw.2 s false).2 (hw.2 s false).1 _ _, fits s hs⟩
  refine flanks_of_fit hJ hw.1 (fun t ht => arc t ▸ fits t ht) fun t ht => ?_
  have h := idle_shield hfit.1 (t := t) (by rw [← hbot, ← hJp]; exact ht)
  rw [arc] at h
  refine (inter_subset_inter_right _ ?_).trans h
  rw [hbot]
  refine near_mono' _ ?_
  show D + ((max J.a J.b : ℕ) : ℝ) * J.L - 40 * J.L ≤ _
  have hL := hJ.pos
  have hab : ((max J.a J.b : ℕ) : ℝ) ≤ 1 := by exact_mod_cast max_le hJ.small.1 hJ.small.2.1
  have ha0 : (0 : ℝ) ≤ J.a := Nat.cast_nonneg _
  nlinarith

end IGBlueprint.R11w.Crl

#print axioms IGBlueprint.R11w.Crl.lift_core
#print axioms IGBlueprint.R11w.Crl.lift_walks
