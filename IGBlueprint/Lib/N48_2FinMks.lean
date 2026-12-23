import IGBlueprint.Lib.N48_2FinCsl
import IGBlueprint.Lib.N48_2FinPrjDefs
import IGBlueprint.Lib.N48_3FinEnd
import IGBlueprint.Lib.N44_1FinCod

/-!
# Node 48.2: the statement at one mark, in a slice

`marked_full`: the reversed curve is at each label before the pole, so the event of the mark has full measure. `Env.mark_slice`: in almost every slice
the statement `markedG` holds at the label of the mark `m`, for each list which covers the labels of the disk, with the projection test as an input.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped Real Classical

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N34_5Fin
open IGBlueprint.Lib.N31_2Fin (dy)
open IGBlueprint.Lib.N36_2Fin.Fie (bas)
open IGBlueprint.Lib.N48_1Fin (pairG)
open IGBlueprint.Lib.N48_3Fin (JJ Fill markedG labelsG endStep)

variable {K : ℝ} {G : HGraph}

/-- **The event of a mark has full measure.** -/
theorem marked_full (hK : narrow K) (hG : Fill K G) {z : SeedList} (hz : ∀ᵐ g ∂JJ K, (pairG K G g).denseVisits z) (j : ℕ) :
    markedAt (pairG K G) (JJ K) (z j) = JJ K := by
  refine Measure.restrict_eq_self_of_ae_mem ?_
  filter_upwards [endStep K G hK hG, hz] with g h1 h2
  set c := pairG K G g
  have h3 : (1 : ℝ) ∈ c.times pole := by rw [h1]; rfl
  obtain ⟨u, hu, hu2⟩ := N2_9.exists_first (isClosed_singleton (x := pole)) c ⟨⟨1, h3.1⟩, by rw [← N17_2Chart.run_coe]; exact h3.2⟩
  have h4 : (u : ℝ) ∈ c.times pole := ⟨u.2, by rw [N17_2Chart.run_coe]; exact hu2⟩
  rw [h1] at h4
  show c.firstTime {pt (z j)} < c.firstTime {pole}
  rw [← hu, h4]
  refine lt_of_le_of_ne (N44_1Fin.Cod.visit_mem c _).2 fun h5 => ?_
  have h6 := N44_1Fin.Cod.visit_run h2 j
  rw [h5, h3.2] at h6
  exact OnePoint.infty_ne_coe _ h6

/-- A record with less information, for a kernel of the second part. -/
theorem given_less {Ω X X' Z Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Z] [MeasurableSpace Y] {P : Measure Ω}
    {B : Ω → X} {R : Ω → Z} {f : Ω → Y} {κ : Z → Measure Y} (hκ : Measurable κ) (hp : ∀ z, IsProbabilityMeasure (κ z)) {e : X → X'} (he : Measurable e)
    (h : Given P (fun ω => (B ω, R ω)) f fun t => κ t.2) : Given P (fun ω => (e (B ω), R ω)) f fun t => κ t.2 := by
  have h1 : Measurable fun t : X × Z => (e t.1, t.2) := (he.comp measurable_fst).prodMk measurable_snd
  exact ⟨h1.comp_aemeasurable h.1, h.2.1, (hκ.comp measurable_snd).aemeasurable, ae_of_all _ fun t => hp _, fun A C hA hC => h.2.2.2.2 _ C (h1 hA) hC⟩

theorem Cut.is_hydro {A : Curve} (h : Cut A) : A.halfCut.hydro 1 (A.halfCut.cap 1) A.hydroChart := by
  have h1 := h.hydroAt.hydro
  rw [← h.hydroAt.ext] at h1
  exact h1

variable {F : WPField (sd (dual K)).r → PlaneRay} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray}

namespace Env
variable (E : Env K G F q L R)
include E

/-- **The colors in the slices**, with one more sure property. -/
theorem col_more (hdy : dy ⊆ range q) (b i m : ℕ) {X : PlaneField → Prop} (hX : ∀ᵐ h ∂PE K b q L R i m, X h) : ∀ᵐ h ∂PE K b q L R i m, ∀ᵐ g ∂JJ K, ∃ h',
    bas (dual K) (q b) q L R i h' = bas (dual K) (q b) q L R i h ∧ gG K b q L R i h' = g ∧ Fct K G F b q L R i m h' ∧ X h' ∧
      ∀ zs, Labs (lE K b q L R i h) (q i) zs → ∀ s, (AA K G b q L R i m h').colorOn K (Wn K G b q L R i m h').1 g zs s := by
  have h1 := E.slice_ae b i m
    (p := fun y g => ∃ h', bas (dual K) (q b) q L R i h' = y ∧ gG K b q L R i h' = g ∧ Fct K G F b q L R i m h' ∧ X h')
    (((E.fct_ae b i m).and hX).mono fun h h0 => ⟨h, rfl, rfl, h0⟩)
  refine (h1.and (E.cvr_slice b i m)).mono fun h h2 => (h2.1.and h2.2).mono fun g h3 => ?_
  obtain ⟨⟨h', e1, e2, f, x⟩, hc⟩ := h3
  have hc' := hc h' f.rdy (le_bas e1) e2
  have key := fun zs hz s => f.color' (zs := zs) E.flow hdy (le_bas e1) hc' hz s
  exact ⟨h', e1, e2, f, x, key⟩

/-- **The statement at one mark, in a slice.** -/
theorem mark_slice (h14 : PrjStep) (hq : ∀ a, q a ∈ dyadicSeeds ⊤) (hdy : dy ⊆ range q) (b i m : ℕ) : ∀ᵐ h ∂PE K b q L R i m,
    ∀ zs, Labs (lE K b q L R i h) (q i) zs → (∀ᵐ g ∂JJ K, (pairG K G g).denseVisits zs) → ∀ j, zs j = lm K b q i m (bas (dual K) (q b) q L R i h) →
      markedG K G zs (zs j) := by
  obtain ⟨ρ, hρ, hρe, h1⟩ := E.slice_mark hq b i m
  filter_upwards [h1, h14 K G F q L R E hq b i m, E.col_more hdy b i m hρe] with h h2 h3 h4 zs hz hv j hj
  have hP := marked_full E.nar E.fill hv j
  unfold markedG
  rw [hP, hj]
  set y := bas (dual K) (q b) q L R i h with hy
  set A := Ap K G (lm K b q i m y) with hA
  set r : HField → Dt := fun g => ρ (y, A g) with hr
  have key : ∀ᵐ g ∂JJ K, Cut (A g) ∧ r g = ((A g).endImage .left, (A g).endImage .right, (r g).2.2.1, (r g).2.2.2) ∧
      (r g).2.2.1 ∈ Icc ((A g).endImage .left) ((A g).endImage .right) ∧ ∀ s, (A g).colorOn K (r g).2.2.1 g zs s := by
    filter_upwards [h4] with g ⟨h', e1, e2, f, x, c⟩
    have e3 : AA K G b q L R i m h' = A g := aa_slice e1 e2
    have e4 : r g = RR K G b q L R i m h' := by rw [← x, e3, e1]
    have e5 : (r g).2.2.1 = (Wn K G b q L R i m h').1 := by rw [e4]; rfl
    have e6 := f.mkd.rsp.mem
    unfold xe at e6
    refine ⟨e3 ▸ f.tw.cut, ?_, ?_, fun s => ?_⟩
    · rw [e4, ← e3]; rfl
    · rw [e5, ← e3]; exact e6
    · rw [e5, ← e3]; exact c zs hz s
  have hB : AEMeasurable (fun g => ((A g, (A g).swept g), r g)) (JJ K) := h2.1
  have hAm : AEMeasurable A (JJ K) := measurable_fst.comp_aemeasurable (measurable_fst.comp_aemeasurable hB)
  have h5 : Given (JJ K) (fun g => ((A g, (A g).swept g), ((A g).endImage .left, (A g).endImage .right, (r g).2.2.1, (r g).2.2.2)))
      (fun g => -(A g).hydroField K g) fun t => kap K t.2 :=
    RMk.given_congr h2 (key.mono fun g hg => Prod.ext rfl hg.2.1) (ae_of_all _ fun _ => rfl)
  have h6 := given_less (kap_meas K) (kap_prob K) (e := Prod.fst) measurable_fst h5
  have ho : ∀ {X : Type} [MeasurableSpace X] {Y : HField → X}, AEMeasurable (fun g => (Y g, ((A g).endImage .left, (A g).endImage .right, (r g).2.2.1, (r g).2.2.2))) (JJ K) →
      ∀ᵐ t ∂(JJ K).map (fun g => (Y g, ((A g).endImage .left, (A g).endImage .right, (r g).2.2.1, (r g).2.2.2))),
        kap K t.2 = ((fun t : ℝ × ℝ × ℝ × ℤ => (twoNewBanks K t.1 t.2.1 t.2.2.1 t.2.2.2).law) ∘ Prod.snd) t := fun {X} _ {Y} hY => by
    have hm : MeasurableSet {t : X × Dt | t.2.1 ≤ t.2.2.2.1 ∧ t.2.2.2.1 ≤ t.2.2.1} :=
      (measurableSet_le (measurable_fst.comp measurable_snd) (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))).inter
        (measurableSet_le (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))) (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    exact ((ae_map_iff hY hm).2 (key.mono fun g hg => hg.2.2.1)).mono fun t ht => kap_eq ht.1 ht.2
  refine ⟨fun g => (r g).2.2.1, fun g => (r g).2.2.2, ⟨hAm, fun c => ρ (y, c), hρ.comp measurable_prodMk_left, key.mono fun g hg => hg.2.1⟩,
    key.mono fun g hg => ⟨hg.1.is_hydro, hg.2.2.1, hg.2.2.2⟩, N7_3Fin.given_congr h6 (ho h6.1), N7_3Fin.given_congr h5 (ho h5.1), h3⟩

end Env
end IGBlueprint.Lib.N48_2Fin
