import IGBlueprint.Lib.N71_2FinSng
import IGBlueprint.Lib.N33_1FinDetChart
import IGBlueprint.Lib.N33_1FinDetMove
import IGBlueprint.Lib.N36_2FinTarAbs
import IGBlueprint.Lib.N36_2FinPhy

/-!
# Node 71.2: the area clock of a filling, in the half-plane

`Timed U f A L p θ`: `p` is the area path of `A.map f` read in the half-plane, `θ` is the time of `A`. `exists_timed`: each curve which fills
`U` by area has them.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N71_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N33_1FinDet
open IGBlueprint.Lib.N33_1Fin (Grows)
open IGBlueprint.Lib.N36_2Fin (Past Sv Prj)
open IGBlueprint.Lib.N17_3Fin (Clocked clocked_fun)

local notation "I" => unitInterval

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- The area path in the half-plane, and the time of the curve. -/
structure Timed (U : Window) (f : SphereMap) (A : Curve) (L : ℝ) (p : ℝ → Sph) (θ : ℝ → ℝ) : Prop where
  pos : 0 < L
  len : areaLength U = L
  path : ∀ t, areaPath U (A.map f) t = f (p t)
  inv : ∀ t, InverseOn f (closure half) (areaPath U (A.map f) t) = p t
  mem : ∀ t, p t ∈ closure half
  cont : Continuous p
  contθ : ContinuousOn θ (Icc 0 L)
  mono : MonotoneOn θ (Icc 0 L)
  maps : MapsTo θ (Icc 0 L) I
  zero : θ 0 = 0
  run : ∀ t ∈ Icc 0 L, A.run (θ t) = p t
  past : ∀ t ∈ Icc 0 L, Past A (θ t) = p '' Icc 0 t
  null : ∀ Z : Set ℂ, Z ⊆ H → volume Z = 0 → volume (Icc 0 L ∩ p ⁻¹' (pt '' Z)) = 0
  visit : ∀ s t, 0 ≤ s → s < t → t ≤ L → ∃ r ∈ Icc s t, p r ∈ half

/-- A curve which fills by area grows. -/
theorem grows_of_fills {U : Window} (hU : Bornology.IsBounded (points U)) (hne : (points U).Nonempty) {c : Curve} (h : c.fillsByArea U) :
    Grows U c := by
  obtain ⟨-, ⟨b, ⟨hb, -, -, hc, ha⟩, -⟩, hm⟩ := h
  have hT := areaLength_pos hU hne
  refine ⟨hm, fun x y hx hxy hy => ?_⟩
  obtain ⟨φ, hφ⟩ := clocked_fun (q := fun u => b (areaLength U * u)) (hb.comp (by fun_prop)).continuousOn
  have hc' : Curve.ofFun (fun u => b (areaLength U * u)) = c := hc
  rw [hc'] at hφ
  obtain ⟨s, hs, hsx⟩ := hφ.surj (show x ∈ I from ⟨hx, hxy.le.trans hy⟩)
  obtain ⟨t, ht, hty⟩ := hφ.surj (show y ∈ I from ⟨hx.trans hxy.le, hy⟩)
  have hst : s < t := by
    by_contra hle
    have := hφ.mono ht hs (not_lt.1 hle)
    rw [hsx, hty] at this; linarith
  have h1 := hφ.image' hs ht
  rw [hsx, hty] at h1
  have h2 := ha (areaLength U * s) (areaLength U * t) (mul_nonneg hT.le hs.1) (by gcongr) (mul_le_of_le_one_right hT.le ht.2)
  refine lt_of_lt_of_le ?_ (measure_mono (inter_subset_inter_right _ (preimage_mono h1)))
  have e : (fun u => b (areaLength U * u)) '' Icc s t = b '' Icc (areaLength U * s) (areaLength U * t) := by
    show (b ∘ fun u => areaLength U * u) '' _ = _
    rw [image_comp, image_mul_left_Icc hT.le hst.le]
  rw [e, h2, ENNReal.ofReal_pos, sub_pos]
  gcongr

/-- The image of the path of a curve. -/
theorem map_on {F : ℝ → Sph} {K : Set Sph} (hK : IsCompact K) (hF : ContinuousOn F I) (hm : ∀ u ∈ I, F u ∈ K) {g : SphereMap}
    (hg : ContinuousOn g K) : (Curve.ofFun F).map g = Curve.ofFun (g ∘ F) := by
  have hR : ∀ u : I, N5_2.rawOf F u = F u := N1_2.ofFun_spec hF
  have e1 : Curve.ofFun F = Curve.ofRaw (N5_2.rawOf F) := rfl
  rw [e1, N17_2Chart.map_ofRaw hK (fun u => by rw [hR]; exact hm u u.2) hg]
  exact (N1_2.ofFun_eq_ofRaw fun u => by show g (N5_2.rawOf F u) = g (F u); rw [hR]).symm

/-- A clock is continuous. -/
theorem clock_cont {c : Curve} {q : ℝ → Sph} {φ : ℝ → ℝ} (h : Clocked c q φ) : ContinuousOn φ I := by
  have h1 : Continuous (fun s : I => (⟨φ s, h.maps s.2⟩ : I)) := by
    refine Monotone.continuous_of_surjective (fun s t hst => h.mono s.2 t.2 hst) fun r => ?_
    obtain ⟨s, hs, e⟩ := h.surj r.2
    exact ⟨⟨s, hs⟩, Subtype.ext e⟩
  exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp h1)

/-- A holomorphic image of a null set is null. -/
theorem null_image' {f : ℂ → ℂ} {E : Set ℂ} (hf : DifferentiableOn ℂ f H) (hE : E ⊆ H) (h0 : volume E = 0) :
    volume (f '' E) = 0 := N33_1FinDet.image_null hf hE h0

theorem exists_timed {U : Window} (hU : Bornology.IsBounded (points U)) {f : SphereMap} {a b : Sph} (hf : StripChart f (onSphere U) a b)
    {A : Curve} (hA : A.trace ⊆ closure half) (h : (A.map f).fillsByArea U) : ∃ L p θ, Timed U f A L p θ := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hc : ContinuousOn f (closure half) := hf.1.1.2
  have hi := hf.2
  have hfU : f '' half = onSphere U := hf.1.1.1.2.2.1.image_eq
  have hne : (points U).Nonempty := ⟨_, (chart_facts hf).2.1.mapsTo (show Complex.I ∈ H by show 0 < Complex.I.im; simp)⟩
  have := finite_winM hU
  have hT := areaLength_pos hU hne
  have eT := winM_real U
  have hgr := grows_of_fills hU hne h
  have F := fair_of (h.1 ▸ subset_closure) hgr
  have hpath := areaPath_eq hU hne F
  have htr : (A.map f).trace = f '' A.trace := N19_2.trace_map_eq hA hc
  set g := InverseOn f (closure half) with hg
  have hgl : ∀ x ∈ closure half, g (f x) = x := fun x hx => by
    have h1 : ∃ y, y ∈ closure half ∧ f y = f x := ⟨x, hx, rfl⟩
    exact hi (Classical.epsilon_spec h1).1 hx (Classical.epsilon_spec h1).2
  have hgc : ContinuousOn g (f '' closure half) := N14_1.continuousOn_inverseOn hK hc hi
  have hin : ∀ t, F.clk t ∈ f '' A.trace := fun t => by
    rw [← htr]
    show (A.map f).run _ ∈ _
    rw [N17_2Window.run_eq]
    exact N17_2Chart.rep_mem_trace _ _
  have hin' : ∀ t, F.clk t ∈ f '' closure half := fun t => image_mono hA (hin t)
  have hpin : ∀ t, g (F.clk t) ∈ A.trace ∧ f (g (F.clk t)) = F.clk t := fun t => by
    obtain ⟨x, hx, e⟩ := hin t
    rw [← e, hgl x (hA hx)]; exact ⟨hx, rfl⟩
  have hpc : Continuous fun t => g (F.clk t) := hgc.comp_continuous F.clk_cont hin'
  have eA : Curve.ofFun (fun u => g (F.clk (areaLength U * u))) = A := by
    have e1 := F.clk_curve (eT.symm ▸ hT)
    rw [eT] at e1
    have e2 : (A.map f).map g = A := by
      rw [N17_2Chart.map_map hK (hK.image_of_continuousOn hc) hA hc (mapsTo_image _ _) hgc]
      exact (N17_2Chart.map_congr hA fun x hx => hgl x hx).trans (N1_1.map_id A)
    have e3 := map_on (F := fun u => F.clk (areaLength U * u)) (hK.image_of_continuousOn hc) (F.clk_cont.comp (by fun_prop)).continuousOn (fun u _ => hin' _) hgc
    rw [e1, e2] at e3
    exact e3.symm
  obtain ⟨φ, hφ⟩ := clocked_fun (q := fun u => g (F.clk (areaLength U * u))) (hpc.comp (by fun_prop)).continuousOn
  rw [eA] at hφ
  set L := areaLength U with hL
  have hD : ∀ {t : ℝ}, t ∈ Icc 0 L → t / L ∈ I := fun ht => ⟨div_nonneg ht.1 hT.le, (div_le_one hT).2 ht.2⟩
  have hLt : ∀ t : ℝ, L * (t / L) = t := fun t => mul_div_cancel₀ _ hT.ne'
  have h0 : φ 0 = 0 := N36_2Fin.Phy.clock_zero hφ
  have hφc : ContinuousOn φ I := clock_cont hφ
  have hhalf : ∀ x ∈ closure half, f x ∈ onSphere U → x ∈ half := fun x hx hxU => by
    rw [← hfU] at hxU
    obtain ⟨y, hy, e⟩ := hxU
    rw [← hi (subset_closure hy) hx e]; exact hy
  refine ⟨L, fun t => g (F.clk t), fun t => φ (t / L), hT, rfl, fun t => ?_, fun t => ?_, fun t => hA (hpin t).1, hpc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpath]; exact (hpin t).2.symm
  · rw [hpath]
  · exact hφc.comp (continuous_id.div_const L).continuousOn fun t ht => hD ht
  · exact fun s hs t ht hst => hφ.mono (hD hs) (hD ht) (by gcongr)
  · exact fun t ht => hφ.maps (hD ht)
  · simp only [zero_div]; exact h0
  · intro t ht
    have := hφ.run _ (hD ht)
    simp only [hLt] at this; exact this
  · intro t ht
    have z0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
    have h1 := hφ.image z0 (hD ht) (hD ht).1
    have h2 := hφ.image' z0 (hD ht)
    rw [h0] at h1 h2
    refine (subset_antisymm h1 h2).trans ?_
    show ((fun t => g (F.clk t)) ∘ fun u => L * u) '' _ = _
    rw [image_comp, image_mul_left_Icc hT.le (hD ht).1, mul_zero, hLt]
  · intro Z hZ hZ0
    have h1 : winM U (f '' (pt '' Z)) = 0 := by
      rw [winM_apply]
      obtain ⟨k1, -, -, -, -, k6⟩ := chart_facts hf
      refine measure_mono_null ?_ (null_image' k1 hZ hZ0)
      rintro w ⟨-, _, ⟨z, hz, rfl⟩, e⟩
      rw [k6 z (hZ hz)] at e
      exact ⟨z, hz, OnePoint.coe_injective e⟩
    have h2 := clk_null F h1
    rw [eT] at h2
    refine measure_mono_null (inter_subset_inter_right _ fun t ht => ?_) h2
    exact ⟨_, ht, (hpin t).2⟩
  · intro s t hs hst ht
    have h1 := F.clk_area hs hst.le (ht.trans_eq eT.symm)
    have h2 : (winM U) (F.clk '' Icc s t) ≠ 0 := fun h0 => by
      rw [measureReal_def, h0, ENNReal.toReal_zero] at h1; linarith
    rw [winM_apply] at h2
    obtain ⟨w, hw, r, hr, e⟩ := nonempty_of_measure_ne_zero h2
    refine ⟨r, hr, hhalf _ (hA (hpin r).1) ?_⟩
    rw [(hpin r).2, e]; exact ⟨w, hw, rfl⟩

end IGBlueprint.Lib.N71_2Fin
