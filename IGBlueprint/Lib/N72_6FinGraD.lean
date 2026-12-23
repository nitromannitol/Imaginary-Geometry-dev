import IGBlueprint.Lib.N72_6FinGraB
import IGBlueprint.Lib.N66_3FinObr

/-!
# Node 72.6, `GraphStep`: the observed times of a traversal

`Gr`, `oba_of` as in `N66_3FinObr`, for the traversal of any radial path, over any probability space.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_6Fin.Gra
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (liftC wp lc wp_cont lc_cont)
open IGBlueprint.Lib.N24_2Fin (cod stp decode_cod cod_cod measurable_cod)
open IGBlueprint.Lib.N21_1Pair (decodeRadial stopRadialCode measurable_stopRadialCode)
open IGBlueprint.Lib.N66_3Fin (Oba Gvm gvm_meas Tcl Hs hs_meas tcl_time tcl_path vp_congr lr lr_cod)

/-- The traversal reads the chart in the closed disk only. -/
theorem Trw.tclm {r : Radial} {j : Trg} (h : Trw r j) : Tcl (Gvm j.F j.C.U) (lr r) j.C.enter j.C.leave (hatX j) (globalTime j) := by
  classical
  refine h.tcl.congr fun t => (ite_eq_left ?_).symm
  obtain ⟨κ, k⟩ := N57_2Fin.exists_kap h.whole h.gen
  have g1 := h.grow.1
  have g2 := h.grow.2.1
  have e1 : lr r (globalTime j t) = j.X.run (j.time (N66_2Fin.rho j.raw t)) := by
    rw [← h.kap k, h.lift, k.run]; rfl
  rw [e1]
  refine g2.2.2.2.1 ?_
  have h3 := N64_8Fin.tm_mem g1 (N66_2Fin.rho j.raw t)
  have h4 : (j.C.piece j.X).trace = j.X.run '' Icc j.a j.b := N15_1.trace_part j.X (N15_4Fin.ft_mem _ _).1 g1.le (N15_4Fin.ft_mem _ _).2
  rw [h4]
  exact ⟨_, ⟨h3.1, h3.2.le⟩, rfl⟩

/-- **The good points of a disk.** -/
def Gr {Ω : Type} (r : Ω → Radial) (j : Ω → Trg) (C : Chamber) (F : SphereMap) : Set Ω :=
  {g | Trw (r g) (j g) ∧ r g ∈ N21_3.Cset ∧ (r g).life = ⊤ ∧ (j g).C = C ∧ (j g).F = F}

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {r : Ω → Radial} {j : Ω → Trg} {C : Chamber} {F : SphereMap} {s : ℕ → ℝ≥0}

/-- **The observed times of a traversal.** -/
theorem oba_of (hr : AEMeasurable r P) (hG : ∀ᵐ g ∂P, g ∈ Gr r j C F) (hF : StripChart F C.U C.enter C.leave) (hs : Function.Injective s) (hd : DenseRange s) :
    Oba P (fun i g => cod (s i) (r g)) s (Gr r j C F) (fun i => {g | ∃ t, 0 < t ∧ globalTime (j g) t = s i})
      (fun i g => Function.invFun (globalTime (j g)) (s i)) (fun g => hatX (j g)) := by
  classical
  have hGv := gvm_meas hF
  -- the traversal of a good field
  have hC : ∀ g ∈ Gr r j C F, Tcl (Gvm F C.U) (lr (r g)) C.enter C.leave (hatX (j g)) (globalTime (j g)) := fun g hg => by
    obtain ⟨a1, -, -, a4, a5⟩ := hg
    have := a1.tclm
    rwa [a4, a5] at this
  have hT : ∀ i, ∀ g ∈ Gr r j C F, ∀ t, globalTime (j g) t = s i → Function.invFun (globalTime (j g)) (s i) = t := fun i g hg t ht => by
    rw [← ht]; exact Function.leftInverse_invFun (hC g hg).mono.injective t
  -- the measurable form of the lift
  have hae : ∀ᵐ g ∂P, g ∈ Gr r j C F ∧ r g = hr.mk r g := by filter_upwards [hG, hr.ae_eq_mk] with g a b using ⟨a, b⟩
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hae)
  have hA : ∀ g ∈ Nᶜ, g ∈ Gr r j C F ∧ r g = hr.mk r g := fun g hg => by by_contra hn; exact hg (hN hn)
  have hAae : ∀ᵐ g ∂P, g ∈ Nᶜ := ae_iff.2 (by simpa using hN0)
  set l : Ω → ℝ≥0 → Sph := fun g t => if g ∈ Nᶜ then wp (N28_1Fin.liftZ t (hr.mk r g).W) else pole with hl
  have hle : ∀ g ∈ Nᶜ, l g = lr (r g) := fun g hg => by
    funext t
    obtain ⟨h1, h2⟩ := hA g hg
    show ite _ _ _ = _
    rw [ite_eq_left hg, ← h2, N28_1Fin.liftZ_eq h1.1.gen]; rfl
  have hlc : ∀ g, Continuous (l g) := fun g => by
    by_cases hg : g ∈ Nᶜ
    · rw [hle g hg]; exact wp_cont.comp (lc_cont (hA g hg).1.1.gen)
    · have : l g = fun _ => pole := funext fun t => ite_eq_right hg
      rw [this]; exact continuous_const
  have hlm : ∀ t, Measurable fun g => l g t := fun t =>
    Measurable.ite hNm.compl (wp_cont.measurable.comp ((N28_1Fin.measurable_liftZ t).comp (N20_1R.measurable_W.comp hr.measurable_mk))) measurable_const
  have hC' : ∀ g ∈ Nᶜ, Tcl (Gvm F C.U) (l g) C.enter C.leave (hatX (j g)) (globalTime (j g)) := fun g hg => by rw [hle g hg]; exact hC g (hA g hg).1
  have hEv : ∀ i, ∀ g ∈ Nᶜ, (g ∈ {g | ∃ t, 0 < t ∧ globalTime (j g) t = s i}) = (g ∈ Hs l C.enter C.leave (s i)) := fun i g hg =>
    propext ((hC' g hg).hit (s i))
  have hT' : ∀ i, ∀ g ∈ Nᶜ ∩ Hs l C.enter C.leave (s i), 0 < Function.invFun (globalTime (j g)) (s i) ∧
      globalTime (j g) (Function.invFun (globalTime (j g)) (s i)) = s i := fun i g hg => by
    obtain ⟨t, ht, h1⟩ := ((hC' g hg.1).hit (s i)).2 hg.2
    rw [hT i g (hA g hg.1).1 t h1]; exact ⟨ht, h1⟩
  have hind : ∀ i {A : Type} [Zero A] (f : Ω → A), {g | ∃ t, 0 < t ∧ globalTime (j g) t = s i}.indicator f =ᵐ[P] (Nᶜ ∩ Hs l C.enter C.leave (s i)).indicator f :=
    fun i A _ f => by
      filter_upwards [hAae] with g hg
      by_cases h1 : g ∈ Hs l C.enter C.leave (s i)
      · rw [indicator_of_mem (show g ∈ Nᶜ ∩ _ from ⟨hg, h1⟩), indicator_of_mem ((hEv i g hg).mpr h1)]
      · rw [indicator_of_notMem (show g ∉ Nᶜ ∩ Hs l C.enter C.leave (s i) from fun h => h1 h.2), indicator_of_notMem fun h => h1 ((hEv i g hg).mp h)]
  refine ⟨fun i => (measurable_cod _).comp_aemeasurable hr, hs, fun a b hab => ⟨stopRadialCode (s a), measurable_stopRadialCode _, ae_of_all _ fun g => cod_cod hab.le _⟩, hG,
    fun i => ?_, fun i => ⟨_, tcl_time hlc hlm hGv hNm.compl hC' (hT' i), hind i _⟩, fun i t => ⟨_, tcl_path hlc hlm hGv hNm.compl hC' (hT' i) t, hind i _⟩,
    fun i g hg g' hg' hE e => ?_, fun g hg a b ha hb hab => ?_, fun g hg a b hab => ?_, fun g hg => hg.1.hval⟩
  · refine NullMeasurableSet.congr (hs_meas hlc hlm C.enter C.leave (s i)).nullMeasurableSet ?_
    filter_upwards [hAae] with g hg using (hEv i g hg).symm
  · -- the code determines the time and the path
    obtain ⟨t, ht, h1⟩ := hE
    obtain ⟨-, h2⟩ := lr_cod hg.2.1 hg.2.2.1 hg'.2.1 hg'.2.2.1 e
    have h3 := ((hC g hg).hit (s i)).1 ⟨t, ht, h1⟩
    have h4 : (∃ t < s i, lr (r g') t = C.enter) ∧ ∀ t ≤ s i, lr (r g') t ≠ C.leave := by
      obtain ⟨⟨a, a1, a2⟩, h5⟩ := h3
      exact ⟨⟨a, a1, (h2 a a1.le).symm.trans a2⟩, fun b hb => by rw [← h2 b hb]; exact h5 b hb⟩
    obtain ⟨t', ht', h1'⟩ := ((hC g' hg').hit (s i)).2 h4
    obtain ⟨-, h6⟩ := vp_congr (Gv := Gvm F C.U) h2 h3.1
    have h7 : t = t' := by rw [(hC g hg).time ht h1, (hC g' hg').time ht' h1', h6]
    refine ⟨⟨t', ht', h1'⟩, by rw [hT i g hg t h1, hT i g' hg' t' h1', h7], fun q hq => ?_⟩
    rw [hT i g hg t h1] at hq
    rw [((hC g hg).path ht h1 hq).2.1, ((hC g' hg').path ht' h1' (h7 ▸ hq)).2.1, h6]
  · obtain ⟨t, -, h1⟩ := ha
    obtain ⟨t', -, h2⟩ := hb
    rw [hT a g hg t h1, hT b g hg t' h2, ← (hC g hg).mono.lt_iff_lt, h1, h2]; exact hab
  · have h1 := (hC g hg).mono hab
    obtain ⟨i, h2⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 h1)
    obtain ⟨t, ht, h3⟩ := intermediate_value_Icc hab.le (hC g hg).cont.continuousOn ⟨h2.1.le, h2.2.le⟩
    have h4 : a < t := (hC g hg).mono.lt_iff_lt.1 (by rw [h3]; exact h2.1)
    have h5 : t < b := (hC g hg).mono.lt_iff_lt.1 (by rw [h3]; exact h2.2)
    refine ⟨i, ⟨t, bot_le.trans_lt h4, h3⟩, ?_⟩
    rw [hT i g hg t h3]; exact ⟨h4, h5⟩

end IGBlueprint.Lib.N72_6Fin.Gra
