import IGBlueprint.Lib.N63_6FinRoom
import IGBlueprint.Lib.N62_4ChartLaunch
import IGBlueprint.Lib.N62_4NormalizedLog

/-!
# Node 63.6: one full set of samples for all charts, with marks in the window

`exists_carrier`: the carrier of 62.4 with an arbitrary measurable reference word. `code_launch`: the launch of a good analytic code
and its pulled-back word. `exists_mark_carrier`: the two together.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Complex
open scoped ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib
open N62_4 N62_4ChartLaw N6_3Nest N4_1

/-- The carrier of 62.4 with a measurable reference word. -/
theorem exists_carrier {k : ℝ} (hk : 0<k) (h41 : N4_6.Launch41 k)
    {X ι : Type} [MeasurableSpace X] [Countable ι] (γ : Measure X) [IsProbabilityMeasure γ]
    (N : ι → Nest) (hN : ∀ i,(N i).valid)
    (F : X → ℂ → ℂ) (arg : X → ℂ → ℝ)
    (hF : Measurable fun p : X × ℂ => F p.1 p.2)
    (ha : Measurable fun p : X × ℂ => arg p.1 p.2)
    (V : ι → Set (Word × X)) (hV : ∀ i,MeasurableSet (V i))
    (R : ι → Word × X → Word) (hR : ∀ i,Measurable (R i))
    (hLaunch : ∀ i w x, w.ready → (w,x)∈V i → ∃ L : Launch,
      L.word=w ∧ L.valid (N i) ∧ (R i (w,x)).ready ∧ (identityLaunch (R i (w,x))).matchesOn (N i) k L ∧
      EqOn (F x) (localCoord L.embed) (points (N i).middle.inside) ∧
      EqOn (arg x) L.arg (points (N i).middle.inside) ∧
      (∀ z ∈ closure (onSphere (N i).outer.inside), value z ∈ QuantumZipper.Hbar ∧
        Tendsto (fun u => pt (F x u)) (𝓝[QuantumZipper.H] (value z)) (𝓝 (L.embed z)))) :
    ∃ G : ∀ i, Word × Fld (N i).middle.inside → Curve,
    ∃ S : ∀ i, X × Curve → Curve, ∃ E : ∀ i, X × HField → Fld (N i).middle.inside,
    ∃ U : Set (Word × (Curve × HField)), MeasurableSet U ∧
      (∀ w,w.ready → ∀ᵐ z ∂paired k w,(w,z)∈U) ∧
      (∀ p ∈ U, ∀ᵐ x ∂γ, ∀ i,(p.1,x)∈V i →
        G i (R i (p.1,x),E i (x,p.2.2))=S i (x,p.2.1)) ∧
      (∀ i x (L : Launch), L.valid (N i) →
        EqOn (F x) (localCoord L.embed) (points (N i).middle.inside) →
        EqOn (arg x) L.arg (points (N i).middle.inside) →
        (∀ z ∈ closure (onSphere (N i).outer.inside), value z ∈ QuantumZipper.Hbar ∧
          Tendsto (fun u => pt (F x u)) (𝓝[QuantumZipper.H] (value z)) (𝓝 (L.embed z))) →
        (∀ c, c.start=pt 0 → c.trace⊆closure half → S i (x,c)=L.segment (N i) c) ∧
        ∀ h,E i (x,h)=L.localField (N i) k h) := by
  choose G hGm hG using fun i=>exists_uniform_reference_graph hk h41 (hN i)
  choose S E hSm hEm hCode using fun i=>N4_6ReceivingCode.exists_receiving_code (hN i) k hF ha
  let P := Word × (Curve × HField)
  let D : Set (P × X) := {p | ∀ i,(p.1.1,p.2)∈V i →
    G i (R i (p.1.1,p.2),E i (p.2,p.1.2.2))=S i (p.2,p.1.2.1)}
  have hD : MeasurableSet D := by
    have he : D=⋂ i,{p : P × X | (p.1.1,p.2)∉V i ∨
      G i (R i (p.1.1,p.2),E i (p.2,p.1.2.2))=S i (p.2,p.1.2.1)} := by
      ext p
      simp [D,imp_iff_not_or]
    rw [he]
    apply MeasurableSet.iInter
    intro i
    exact (((measurable_fst.fst.prodMk measurable_snd) (hV i)).compl).union
      (measurableSet_eq_fun ((hGm i).comp (((hR i).comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
        ((hEm i).comp (measurable_snd.prodMk measurable_fst.snd.snd))))
        ((hSm i).comp (measurable_snd.prodMk measurable_fst.snd.fst)))
  let U : Set P := {p | ∀ᵐ x ∂γ,(p,x)∈D}
  have hU : MeasurableSet U := by
    have he : U={p | γ (Prod.mk p ⁻¹' Dᶜ)=0} := by
      ext p
      simp only [U,mem_ofPred_eq,ae_iff]
      rfl
    rw [he]
    exact (measurable_measure_prodMk_left hD.compl) (measurableSet_singleton 0)
  refine ⟨G,S,E,U,hU,?_,fun p hp=>hp,hCode⟩
  intro w hw
  have := isProbabilityMeasure_paired hk hw.1
  have hDw : MeasurableSet {p : (Curve × HField) × X | ((w,p.1),p.2)∈D} :=
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd) hD
  apply (Measure.ae_ae_comm hDw).2
  apply ae_of_all
  intro x
  apply ae_all_iff.2
  intro i
  by_cases hx : (w,x)∈V i
  · obtain ⟨L,hwL,hL,hr,hM,hf,harg,hlim⟩ := hLaunch i w x hw hx
    have h := hG i (R i (w,x)) hr L hL hM
    rw [hwL] at h
    filter_upwards [h,ae_paired_geom hk hw.1] with z hz hg _
    obtain ⟨hs,he⟩ := hCode i x L hL hf harg hlim
    rw [hs z.1 hg.1 hg.2,he]
    exact hz
  · exact ae_of_all _ fun z hz=>(hx hz).elim

theorem code_sym {X : ℕ → ℝ} (hX : X ∈ ChartCodeGood) : Sym (primCode X) (logCode X) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := chart_code_geometry hX
  exact ⟨h2, h3, h1, chart_code_upper hX, h4, fun z hz => (h5 z hz).symm, symmetric_real_jets h7⟩

theorem Sym.wl {L θ : ℂ → ℂ} (S : Sym L θ) {c : ℝ} (h0 : 0 < c) (h1 : c ≤ 1) : Wl (fun y : ℝ => (L y).re) c := by
  have hs : Ioo (-c) c ⊆ Ioo (-1:ℝ) 1 := Ioo_subset_Ioo (by linarith) h1
  refine ⟨h0, S.mono.mono hs, fun y hy => ?_, S.zero_re⟩
  exact (Complex.continuous_re.continuousAt.comp ((S.deriv_at (real_ball (hs hy))).continuousAt.comp
    Complex.continuous_ofReal.continuousAt)).continuousWithinAt

/-- The words without spurious marks with the good codes. -/
def cnSet (k : ℝ) : Set (Word × (ℕ → ℝ)) := {p | cn k p.1 = p.1 ∧ p.2 ∈ ChartCodeGood}

/-- The pulled-back word of a code. -/
def cw (k : ℝ) (i : DiskRadii) (p : Word × (ℕ → ℝ)) : Word := rw' k p.1 (fun y : ℝ => (primCode p.2 y).re) (i.1.2.2 : ℝ)

theorem radii_pos (i : DiskRadii) : (0:ℝ) < (i.1.2.2 : ℝ) := by
  exact_mod_cast i.2.1.trans (i.2.2.1.trans i.2.2.2.1)

theorem radii_lt (i : DiskRadii) : (i.1.2.2 : ℝ) < 1 := by exact_mod_cast i.2.2.2.2

/-- **The launch of a good code.** -/
theorem code_launch {k : ℝ} (hk : 0 < k) (i : DiskRadii) {w : Word} {X : ℕ → ℝ} (hw : w.ready) (hV : (w,X) ∈ cnSet k) :
    ∃ L : Launch, L.word = w ∧ L.valid (diskRadiiNest i) ∧ (cw k i (w,X)).ready ∧
      (identityLaunch (cw k i (w,X))).matchesOn (diskRadiiNest i) k L ∧
      EqOn (primCode X) (localCoord L.embed) (points (diskRadiiNest i).middle.inside) ∧
      EqOn (fun z => (logCode X z).im) L.arg (points (diskRadiiNest i).middle.inside) ∧
      (∀ z ∈ closure (onSphere (diskRadiiNest i).outer.inside), value z ∈ QuantumZipper.Hbar ∧
        Tendsto (fun u => pt (primCode X u)) (𝓝[QuantumZipper.H] (value z)) (𝓝 (L.embed z))) := by
  obtain ⟨hcn, hX⟩ := hV
  have S := code_sym hX
  have W := S.wl (radii_pos i) (radii_lt i).le
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := chart_code_geometry hX
  have hV' : (openingWord w, X) ∈ diskCodeValid ChartCodeGood primCode i := by
    refine ⟨hX, fun s y hy _ => ?_⟩
    obtain ⟨b, hb⟩ := hy
    cases s <;> simp [openingWord, Word.adjacent, Word.atSide, Side.select] at hb <;> exact hb.1
  obtain ⟨L, e1, e2, e3, e4, e5, e6⟩ := disk_code_certificate (openingWord_ready hw) hV' k h1 h2 h3 h4 h5 h6 h7
  have he := disk_code_embed_eq h2.continuousOn e6
  let L' : Launch := ⟨w, L.embed, L.arg⟩
  refine ⟨L', rfl, ⟨hw, e2.2⟩, W.ready hk hw, fun x hx => ?_, e4, e5, e6⟩
  have hx' : x ∈ Ioo (-(i.1.2.2:ℝ)) (i.1.2.2:ℝ) := hx
  have hwall : L'.wall x = (primCode X x).re := by
    show (value (L.embed (realPt x))).re = _
    rw [he (show realPt x ∈ _ from ?_)]
    · rfl
    · change pt (x:ℂ) ∈ closure (onSphere (hCap (i.1.2.2 : ℝ)))
      rw [onSphere_hCap, closure_semi (radii_pos i)]
      refine ⟨x, ⟨by simp, ?_⟩, rfl⟩
      rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_lt.2 hx').le
  have hm := W.matches hk w hx'
  rw [hcn] at hm
  refine ⟨?_, (e3 x hx).2.1, ?_⟩
  · show x ∈ (cw k i (w,X)).marks ↔ L'.wall x ∈ w.marks
    rw [hwall]; exact hm.1
  · show x ∉ (cw k i (w,X)).marks → (cw k i (w,X)).heights k x = w.heights k (L'.wall x)
    rw [hwall]; exact hm.2

theorem meas_cnSet (k : ℝ) (hG : MeasurableSet ChartCodeGood) : MeasurableSet (cnSet k) :=
  (measurableSet_eq_fun ((meas_cn k).comp measurable_fst) measurable_fst).inter (measurable_snd hG)

/-- A measurable version of the pulled-back word. -/
theorem meas_cw (k : ℝ) (hG : MeasurableSet ChartCodeGood) (i : DiskRadii) :
    ∃ R : Word × (ℕ → ℝ) → Word, Measurable R ∧ ∀ p ∈ cnSet k, cw k i p = R p := by
  have hr : Measurable fun x : (Word × (ℕ → ℝ)) × ℝ => (primCode x.1.2 x.2).re :=
    Complex.measurable_re.comp (measurable_primCode.comp ((measurable_snd.comp measurable_fst).prodMk
      (Complex.measurable_ofReal.comp measurable_snd)))
  have hw : ∀ p ∈ cnSet k, Wl (fun y : ℝ => (primCode p.2 y).re) (i.1.2.2 : ℝ) := fun p hp =>
    (code_sym hp.2).wl (radii_pos i) (radii_lt i).le
  obtain ⟨R, h1, h2⟩ := meas_room (Ω := Word × (ℕ → ℝ)) (E := cnSet k) (V := Prod.fst)
    (r := fun x => (primCode x.1.2 x.2).re) (meas_cnSet k hG) k (i.1.2.2 : ℝ) measurable_fst hr hw
  exact ⟨R, h1, fun p hp => h2 p hp⟩

end IGBlueprint.Lib.N63_6Fin
