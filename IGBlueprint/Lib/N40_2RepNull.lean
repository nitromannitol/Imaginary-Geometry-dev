import IGBlueprint.Lib.N40_2RepStep
import IGBlueprint.Lib.N40_2RepFillB
import IGBlueprint.Lib.N40_2RepTurnA
import IGBlueprint.Lib.N21_1DiskMarginal

/-!
# Node 40.2, repaired form: regular paths and filled centres off a null set

`nul_from`, `nul_fill`: off a null set of pairs of a good state and a field the path is regular and starts from the word of
the state, and the field fills the centre.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_2Rep
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor LQGMetric

variable {S : List (ℝ × ℤ)} {j : ℕ} {y : St} {e : PlaneRay} {d : Radial} {p : Seed} {K θ θ' : ℝ} {a : CircleWord}
  {F : CircleWord → DiskField → Radial}

/-! ### The places of a word -/

def pl (a : CircleWord) (i : ℕ) : ℝ := (a.data[i]?).elim 0 fun x => x.1

theorem measurable_pl (i : ℕ) : Measurable fun a : CircleWord => pl a i :=
  (RMk.measurable_elim measurable_fst 0).comp (RMk.measurable_getElem i)

theorem pl_wd (w : ℝ) (v : ℕ → ℝ) {i : ℕ} (hi : i < S.length) : pl (wd S w v) i = v i := by
  unfold pl wd
  rw [List.getElem?_ofFn]; simp [hi]

theorem wd_congr {w w' : ℝ} {v v' : ℕ → ℝ} (h : w = w') (hv : ∀ i < S.length, v i = v' i) : wd S w v = wd S w' v' := by
  unfold wd
  rw [h]
  congr 2
  funext i
  rw [hv i i.2]

theorem eq_wd (h : shape a = S) : a = wd S a.w (pl a) := by
  subst h
  unfold wd
  obtain ⟨w, l⟩ := a
  congr 1
  refine List.ext_getElem (by simp [shape]) fun i h1 h2 => ?_
  simp [shape, pl]

theorem tw_wd (c w : ℝ) (v : ℕ → ℝ) : tw c (wd S w v) = wd S (w + c) fun i => v i + c := by
  unfold tw wd
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

theorem tw_eq (h : shape a = S) (c : ℝ) : tw c a = wd S (a.w + c) fun i => pl a i + c := by
  conv_lhs => rw [eq_wd h, tw_wd]

/-! ### Regular paths -/

/-- The path is not regular, or it does not start from the word. -/
def badF (F : CircleWord → DiskField → Radial) (S : List (ℝ × ℤ)) (j : ℕ) : Set (St × DiskField) :=
  {x | F x.1.2.2.2.2 x.2 ∈ RegEv S j ∧ (F x.1.2.2.2.2 x.2).W 0 = x.1.2.2.2.2.w ∧
    ∀ i : Fin S.length, (F x.1.2.2.2.2 x.2).V i 0 = pl x.1.2.2.2.2 i}ᶜ

theorem measurableSet_badF (hF : Choice p F) : MeasurableSet (badF F S j) := by
  have h1 := measurable_rawF hF
  have hw : Measurable fun x : St × DiskField => x.1.2.2.2.2 := measurable_fst.snd.snd.snd.snd
  refine MeasurableSet.compl ((h1 (measurableSet_RegEv S j)).inter (MeasurableSet.inter ?_ ?_))
  · exact measurableSet_eq_fun ((N21_2Fin.measurable_radW 0).comp h1) (RMk.measurable_cw.comp hw)
  · exact measurableSet_setOfPred.2 (Measurable.forall fun i => measurableSet_setOfPred.1
      (measurableSet_eq_fun ((N21_2Fin.measurable_radV i 0).comp h1) ((measurable_pl i).comp hw)))

theorem from_of (hS : shape a = S) {b : DiskField} (h1 : F a b ∈ RegEv S j) (h2 : (F a b).W 0 = a.w)
    (h3 : ∀ i : Fin S.length, (F a b).V i 0 = pl a i) : From S j a (F a b) := by
  refine ⟨reg_of_mem h1, ?_⟩
  rw [atCut_eq_wd hS]
  conv_rhs => rw [eq_wd hS]
  exact wd_congr h2 fun i hi => h3 ⟨i, hi⟩

theorem from_of_not_bad (hy : Held S j y e) {b : DiskField} (h : (y, b) ∉ badF F S j) :
    From S j y.2.2.2.2 (F y.2.2.2.2 b) := by
  obtain ⟨h1, h2, h3⟩ := not_not.1 h
  exact from_of hy.shp h1 h2 h3

theorem Stage.ae_bad (h : Stage p S j θ) (hp : p.sector K) (hF : Choice p F) (hS : shape a = S) (ho : a.ordered) :
    ∀ᵐ b ∂fieldLaw p a, F a b ∈ RegEv S j ∧ (F a b).W 0 = a.w ∧ ∀ i : Fin S.length, (F a b).V i 0 = pl a i := by
  have hq : 0 < p.q := hp.2.2.1.1
  have h1 := h.strict hp hS ho
  have h2 := ae_regEv (ordinary_of_sector hp) h1 hS (h.shp.offset hS h1.lt) (p.b / Real.sqrt p.q)
  have h3 := ae_read (q := fun x => x.1 ∈ RegEv S j ∧ x.1.atCut a 0 = a) hF hq ho h1.legal (ae_dlaw_fst hq ho h2)
  filter_upwards [h3] with b hb
  obtain ⟨h4, h5⟩ := hb
  refine ⟨h4, congrArg CircleWord.w h5, fun i => ?_⟩
  conv_rhs => rw [← h5, atCut_eq_wd hS, pl_wd _ _ i.2]

theorem nul_from (h : Stage p S j θ) (hp : p.sector K) (hF : Choice p F) : Nul p S j (badF F S j) :=
  ⟨measurableSet_badF hF, fun _ ⟨_, hy⟩ => (h.ae_bad hp hF hy.shp hy.ord).mono fun _ hb hn => hn hb⟩

/-! ### Filled centres -/

theorem measurable_harm (p : Seed) : Measurable fun a : CircleWord => regular dWin (a.harmonic p.q p.C) := by
  refine N25_2.measurable_fld_iff.2 fun φ => ?_
  have he : (fun a : CircleWord => regular dWin (a.harmonic p.q p.C) φ) = fun a => against (a.harmonic p.q p.C) φ :=
    funext fun a => N25_2.regular_apply ((contOn_harmonic a p.q p.C).locallyIntegrableOn dWin.isOpen.measurableSet) φ
  rw [he]
  exact (RepDisk.measurable_againstPar φ).comp (measurable_id.prodMk (measurable_const (a := ((p.q, 0, p.C) : ℝ × ℝ × ℝ))))

theorem exists_fillset (p : Seed) : ∃ N : Set (St × DiskField), (∀ S j, Nul p S j N) ∧
    ∀ y b, (y, b) ∉ N → Fills b := by
  set G := toMeasurable (gffLaw dWin fun _ => (0:ℝ)) {g : DiskField | ¬ Fills g} with hG
  have hlaw (a : CircleWord) : fieldLaw p a = (gffLaw dWin fun _ => (0:ℝ)).map fun h => h + regular dWin (a.harmonic p.q p.C) :=
    N21_1Pair.diskGffLaw_eq_map_add ((contOn_harmonic a p.q p.C).locallyIntegrableOn dWin.isOpen.measurableSet)
  have hm : Measurable fun x : St × DiskField => x.2 - regular dWin (x.1.2.2.2.2.harmonic p.q p.C) := by
    refine N25_2.measurable_fld_iff.2 fun φ => ?_
    have h1 : Measurable fun x : St × DiskField => x.2 φ := (N25_2.measurable_eval φ).comp measurable_snd
    have h2 : Measurable fun x : St × DiskField => regular dWin (x.1.2.2.2.2.harmonic p.q p.C) φ :=
      (N25_2.measurable_eval φ).comp ((measurable_harm p).comp measurable_fst.snd.snd.snd.snd)
    exact h1.sub h2
  have hfr (a : CircleWord) : Fills (regular dWin (a.harmonic p.q p.C)) := fills_regular (contOn_harmonic a p.q p.C)
  have h0 : (gffLaw dWin fun _ => (0:ℝ)) G = 0 := by
    rw [hG, measure_toMeasurable]
    have h1 := ae_fills p default
    rw [hlaw] at h1
    have h2 := ae_of_ae_map (N25_2.measurable_add_fld _).aemeasurable h1
    refine ae_iff.1 (h2.mono fun g hg => ?_)
    have := hg.sub (hfr default)
    rwa [add_sub_cancel_right] at this
  refine ⟨_, fun S j => ⟨hm (measurableSet_toMeasurable _ _ : MeasurableSet G), fun y _ => ?_⟩, fun y b h => ?_⟩
  · have h1 : MeasurableSet {b : DiskField | ¬ (y, b) ∈ (fun x : St × DiskField =>
        x.2 - regular dWin (x.1.2.2.2.2.harmonic p.q p.C)) ⁻¹' G} :=
      ((hm.comp measurable_prodMk_left) (measurableSet_toMeasurable _ _ : MeasurableSet G)).compl
    rw [hlaw]
    refine (ae_map_iff (N25_2.measurable_add_fld _).aemeasurable h1).2 ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with g hg h1
    refine hg ?_
    have h2 : g + regular dWin (y.2.2.2.2.harmonic p.q p.C) - regular dWin (y.2.2.2.2.harmonic p.q p.C) ∈ G := h1
    rwa [add_sub_cancel_right] at h2
  · have h1 : Fills (b - regular dWin (y.2.2.2.2.harmonic p.q p.C)) := by
      by_contra hn
      exact h (subset_toMeasurable _ _ hn)
    have := h1.add (hfr y.2.2.2.2)
    rwa [sub_add_cancel] at this

end IGBlueprint.Lib.N40_2Rep
