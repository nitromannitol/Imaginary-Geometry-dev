import IGBlueprint.Lib.N11_4JnuStk
import IGBlueprint.Lib.N11_4CrlCore
import IGBlueprint.Lib.S2_WallChange

/-!
# Node 11.4, the join with the repaired rear clause `beyondU`: the crossing lift

From `N11_4CrlBox`, `N11_4CrlCore`, `N11_4CrlLift`.
Copies with these replacements: `openRoute` becomes `openRouteU`, `Supported` becomes `SupportedU`, `DepartureStmt` becomes
`DepartureStmtU`, and `bounds` reads `n11_3WU` in place of `n11_3_wide`. The names are the old ones, the name space is new.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.R11w.Jnu

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Protected
open IGBlueprint.Lib.N11_4Gate IGBlueprint.Lib.N11_4ProtectedStroke
open IGBlueprint.Lib.N11_3Rmu (DepartureStmtU openRouteU_mono SingleWU N11_3WU)
open IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Rec IGBlueprint.R11w.Wall IGBlueprint.Root11_4Redraw
open IGBlueprint.R11w.Crl
open IGBlueprint.Lib.N14_1FinTrcRom (beyondU)


theorem bounds {k δ B H : ℝ} (hk : ordinary k) (hd : 0 < δ) (hB : 0 < B) (hH : 0 < H) {N : ℕ}
    {r : Side → ℝ} (hr : ∀ s, -2 < r s) {F : BoxData} (hF : N11_4R.boxValid F N H)
    (hq : F.fixed.launch ∉ F.box.w) {A : Comparison 1} (hA : departureW F A r N B δ H) :
    ∃ p M : ℝ, 0 < p ∧
      (∀ f : Curve → ℝ≥0∞, Measurable f →
        ∫⁻ u, f (F.box.crossing u) ∂frontLaw F A.before.d k ≤
          ENNReal.ofReal (Real.exp M) * ∫⁻ s, f s ∂F.base k) ∧
      ∀ f : Curve → ℝ≥0∞, Measurable f → (∀ s, f s ≠ 0 → F.openRouteU A r δ s) →
        ENNReal.ofReal (Real.exp (-M)) * (ENNReal.ofReal p * ∫⁻ s, f s ∂F.base k) ≤
          ∫⁻ u, f (F.box.crossing u) ∂frontLaw F A.before.d k := by
  obtain ⟨p, M, hp, -, -, hdep⟩ := N11_3Rmu.n11_3WU k δ B H hk hd hB hH N r hr F hF hq
  have := N11_3Rmu.front_boundsWRt beyondU (bareStroke A) F k hF.1 hdep hA rfl
  exact ⟨p, M, hp, this.2⟩

/-- A crossing set which is null for the opening is null for every departure. -/
theorem upper_null {k δ B H : ℝ} (hk : ordinary k) (hd : 0 < δ) (hB : 0 < B) (hH : 0 < H) {N : ℕ}
    {r : Side → ℝ} (hr : ∀ s, -2 < r s) {F : BoxData} (hF : N11_4R.boxValid F N H)
    (hq : F.fixed.launch ∉ F.box.w) {A : Comparison 1} (hA : departureW F A r N B δ H)
    {S : Set Curve} (hS : MeasurableSet S) (h0 : F.base k S = 0) :
    frontLaw F A.before.d k (F.box.crossing ⁻¹' S) = 0 := by
  obtain ⟨p, M, -, up, -⟩ := bounds hk hd hB hH hr hF hq hA
  have h := up (S.indicator 1) (measurable_one.indicator hS)
  have e : (fun u => S.indicator (1 : Curve → ℝ≥0∞) (F.box.crossing u)) =
      (F.box.crossing ⁻¹' S).indicator 1 := rfl
  rw [e, lintegral_indicator_one hS, h0, mul_zero,
    lintegral_indicator_one (hS.preimage (N11_3Fin.meas_crossing hF.1))] at h
  exact le_antisymm h bot_le

/-- A crossing set with open routes which is null for a departure is null for the opening. -/
theorem lower_null {k δ B H : ℝ} (hk : ordinary k) (hd : 0 < δ) (hB : 0 < B) (hH : 0 < H) {N : ℕ}
    {r : Side → ℝ} (hr : ∀ s, -2 < r s) {F : BoxData} (hF : N11_4R.boxValid F N H)
    (hq : F.fixed.launch ∉ F.box.w) {A : Comparison 1} (hA : departureW F A r N B δ H)
    {S : Set Curve} (hS : MeasurableSet S) (hroute : ∀ c ∈ S, F.openRouteU A r δ c)
    (h0 : frontLaw F A.before.d k (F.box.crossing ⁻¹' S) = 0) : F.base k S = 0 := by
  obtain ⟨p, M, hp, -, low⟩ := bounds hk hd hB hH hr hF hq hA
  have h := low (S.indicator 1) (measurable_one.indicator hS)
    fun s hs => hroute s (by by_contra hn; exact hs (indicator_of_notMem hn _))
  have e : (fun u => S.indicator (1 : Curve → ℝ≥0∞) (F.box.crossing u)) =
      (F.box.crossing ⁻¹' S).indicator 1 := rfl
  rw [e, lintegral_indicator_one hS,
    lintegral_indicator_one (hS.preimage (N11_3Fin.meas_crossing hF.1)), h0] at h
  have h1 := le_antisymm h bot_le
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact absurd (ENNReal.ofReal_eq_zero.1 h2) (not_le.2 (Real.exp_pos _))
  · rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd (ENNReal.ofReal_eq_zero.1 h3) (not_le.2 hp)
    · exact h3

/-- **The lift of null sets.** `A` is a departure whose finer tube `X` can be followed after every
crossing of the family, `A'` any departure through the same box. A crossing set which is null for
`A` is null for `A'`. -/
theorem crossing_null {k δ B H δ' B' H' : ℝ} (hk : ordinary k) (hd : 0 < δ) (hB : 0 < B) (hH : 0 < H)
    (hd' : 0 < δ') (hB' : 0 < B') (hH' : 0 < H') {N N' : ℕ} {r r' : Side → ℝ} (hr : ∀ s, -2 < r s)
    (hr' : ∀ s, -2 < r' s) {F : BoxData} (hF : N11_4R.boxValid F N H) (hF' : N11_4R.boxValid F N' H')
    (hq : F.fixed.launch ∉ F.box.w) {X : Tube} (hX : Narrower F X N) {A A' : Comparison 1}
    (hA : departureW F A r N B δ H) (hA' : departureW F A' r' N' B' δ' H')
    (hroute : ∀ c ∈ F.K, (narrowBox F X).openRouteU A r δ c) {S : Set Curve} (hS : MeasurableSet S)
    (h0 : frontLaw F A.before.d k (F.box.crossing ⁻¹' S) = 0) :
    frontLaw F A'.before.d k (F.box.crossing ⁻¹' S) = 0 := by
  have hK : MeasurableSet F.K := hF.2.2.2.2.2.2.1.1
  have h1 : (narrowBox F X).base k (S ∩ F.K) = 0 := by
    refine lower_null hk hd hB hH hr (valid_narrow hF hX) hq (departureW_narrow hX hA) (hS.inter hK)
      (fun c hc => hroute c hc.2) ?_
    refine le_antisymm (((frontLaw_narrow hF hX _ k) _).trans ?_) bot_le
    exact (measure_mono (preimage_mono inter_subset_left)).trans h0.le
  have h2 : F.base k S = 0 := by
    refine le_antisymm ((measure_mono (t := S ∩ F.K ∪ F.Kᶜ) fun c hc => ?_).trans
      ((measure_union_le _ _).trans ?_)) bot_le
    · by_cases h : c ∈ F.K
      · exact Or.inl ⟨hc, h⟩
      · exact Or.inr h
    · rw [show F.base k (S ∩ F.K) = 0 from h1, base_compl k hF, add_zero]
  exact upper_null hk hd' hB' hH' hr' hF' hq hA' hS h2

theorem lift_core (hdep : DepartureStmtU) {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid)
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

/-- **The crossing lift at the junctions of the redrawn chord.** -/
theorem lift_of_data (hdep : DepartureStmtU) {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid)
    {L : ℝ} {A : Scheme} {w : Walks} (hw : usable (shields w)) {E : Set Curve} {R : Curve → Curve}
    (X : XData k p L A w E R) (hclear : p.clearEnds (X.D₀ - 40 * L)) :
    CrossingLift k p X.J₀ w X.D₀ := by
  intro G hG
  have hL : 0 < L := X.len ▸ X.ok₀.pos
  have h := lift_core hdep hk hp X.ok₀ X.bottom X.prof X.used_mid₀ (by linarith [hclear.1])
    (by rw [X.len]; exact hclear) hw X.used₀ (fun hne => ?_) hG
  · exact h.mono fun u hu _ => hu
  have : (ae (fr k X.J₀ (redrawData k p (shields w)) X.D₀)).NeBot := ae_neBot.2 hne
  obtain ⟨u, hu⟩ := X.mid.exists
  exact hu.flanks₀

end IGBlueprint.R11w.Jnu
