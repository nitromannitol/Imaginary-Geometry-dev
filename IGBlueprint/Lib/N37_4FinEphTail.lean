import IGBlueprint.Lib.N50_2FinSpl
import IGBlueprint.Lib.N53_4FinOwn
import IGBlueprint.Lib.N43_4FinClk
import IGBlueprint.Lib.N4_6Zip
import IGBlueprint.Lib.N18_1FinPth

/-!
# Node 37.4, `EndPath`: the clock of the fresh part of a chord

`tail_clk`: if the path of a good stage `a` is its segment up to `t` followed by the image of a simple chord `d` under the chart at `t`, then the image of
`d` is the path of `a` after the time `t`, on a strictly increasing clock.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_4Fin.Eph

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.StrongMarkov (GoodSt)
open IGBlueprint.Lib.N53_4Fin (Pst exists_clk)

local notation "I" => unitInterval

/-- The chart of the past is constant on no interval of a simple chord. -/
theorem zip_live {a : Stage} (ha : a ∈ GoodSt) {t : ℝ≥0} (ht : 0 < t) {d : Curve} (hd : d.Simple) (hc : d.trace ⊆ closure half) {x y : ℝ}
    (hx : x ∈ I) (hy : y ∈ I) (hxy : x < y) : ∃ z ∈ Icc x y, a.zipChart t (d.run z) ≠ a.zipChart t (d.run x) := by
  by_contra! h
  have hs : Icc x y ⊆ I := Icc_subset_Icc hx.1 hy.2
  have h1 := N4_6Zip.zipChart_fibres ht (N18_1Fin.rtr_trace ha) (LiftedFuture.realDriver_cont ha.2.2.1.1) (LiftedFuture.realDriver_zero' ha.2.2.2)
    (lt_add_one (t : ℝ)) (fun _ _ => rfl) (a.zipChart t (d.run x))
  have h2 : (d.run '' Icc x y).Subsingleton := h1 _ (by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hc ⟨z, hs hz, rfl⟩, h z hz⟩) (isPreconnected_Icc.image _ (N17_2Window.continuous_run d).continuousOn)
  exact hxy.ne (hd hx hy (h2 ⟨x, ⟨le_rfl, hxy.le⟩, rfl⟩ ⟨y, ⟨hxy.le, le_rfl⟩, rfl⟩))

/-- Two times of the clock with the same past are equal. -/
theorem past_inj {c : Curve} {β : Stage} {Φ : ℝ≥0 → ℝ} (C : N53_4Fin.Clk c β Φ) (hg : β ∈ GoodSt) {r t : ℝ≥0}
    (h : β.η '' Icc 0 r = β.η '' Icc 0 t) : r = t := by
  have key : ∀ {r t : ℝ≥0}, β.η '' Icc 0 r = β.η '' Icc 0 t → ¬ r < t := fun {r t} h hlt => by
    obtain ⟨v, hv, -, hn⟩ := C.grow hg (by rw [← C.zero]; exact C.mono.monotone zero_le) (C.mono hlt) (C.lt t).le
    refine hn ?_
    rw [C.past, h, ← C.past]
    exact ⟨v, ⟨(show (0:ℝ) ≤ Φ r by rw [← C.zero]; exact C.mono.monotone zero_le).trans hv.1.le, hv.2.le⟩, rfl⟩
  exact le_antisymm (not_lt.1 (key h.symm)) (not_lt.1 (key h))

/-- **The clock of the fresh part.** -/
theorem tail_clk {a : Stage} (ha : a ∈ GoodSt) {t : ℝ≥0} (ht : 0 < t) {d : Curve} (hd : d.Simple) (hc : halfChord d)
    (hp : a.path = (a.segment t).join (d.map (a.zipChart t))) :
    ∃ (Φ : ℝ≥0 → ℝ) (g : ℝ → ℝ), N53_4Fin.Clk a.path a Φ ∧ ContinuousOn g I ∧ StrictMonoOn g I ∧ g 0 = Φ t ∧ g 1 = 1 ∧
      ∀ x ∈ I, a.path.run (g x) = a.zipChart t (d.run x) := by
  obtain ⟨Φ, C⟩ := exists_clk ha rfl
  obtain ⟨hZc, -, hZi⟩ := N8_2Fin.zip_facts ha ht
  have hZ0 := (N50_2Fin.split_path ha ht).2.2.1
  have hηc := N2_5.continuous_eta_of_generated ha.1
  have hdc := N17_2Window.continuous_run d
  have hdm : ∀ x ∈ I, d.run x ∈ closure half := fun x hx => hc.2.2 ⟨x, hx, rfl⟩
  have hd0 : d.run 0 = pt 0 := hc.1
  have hd1 : d.run 1 = pole := hc.2.1
  have hZd : ContinuousOn (fun x => a.zipChart t (d.run x)) I := hZc.comp hdc.continuousOn hdm
  -- the path as one function
  let F : ℝ → Sph := fun u => if u ≤ 1 / 2 then pt (a.η ((t : ℝ) * (2 * u)).toNNReal) else a.zipChart t (d.run (2 * u - 1))
  have hF1 : ∀ u ≤ 1 / 2, F u = pt (a.η ((t : ℝ) * (2 * u)).toNNReal) := fun u hu => ite_eq_left hu
  have hF2 : ∀ u, 1 / 2 ≤ u → F u = a.zipChart t (d.run (2 * u - 1)) := fun u hu => by
    rcases hu.eq_or_lt with h | h
    · rw [hF1 u h.ge, ← h, show 2 * (1 / 2 : ℝ) - 1 = 0 by norm_num, hd0, hZ0, show (t : ℝ) * (2 * (1 / 2)) = t by ring, Real.toNNReal_coe]
    · exact ite_eq_right (not_le.2 h)
  have hFc : ContinuousOn F I := by
    have e : I = Icc 0 (1 / 2) ∪ Icc (1 / 2) (1:ℝ) := (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
    rw [e]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · refine ContinuousOn.congr (Continuous.continuousOn ?_) fun u hu => hF1 u hu.2
      exact OnePoint.continuous_coe.comp (hηc.comp (continuous_real_toNNReal.comp (by fun_prop)))
    · refine ContinuousOn.congr (hZd.comp (f := fun u : ℝ => 2 * u - 1) (by fun_prop) fun u hu => ?_) fun u hu => hF2 u hu.1
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hpF : a.path = Curve.ofFun F := by
    let CF : RawCurve := ⟨fun u => F u, hFc.domRestrict⟩
    have e1 : d.map (a.zipChart t) = Curve.ofRaw ⟨fun u : I => a.zipChart t (d.run u), hZd.domRestrict⟩ := N1_2.ofFun_eq_ofRaw fun _ => rfl
    rw [hp, e1, N8_2Fin.segment_raw hηc, N1_2.ofFun_eq_ofRaw (q := CF) fun _ => rfl]
    refine N8_2Fin.join_ofRaw ?_ (fun u hu => ?_) fun u hu => ?_
    · show pt (a.η ((t : ℝ) * ((1 : I) : ℝ)).toNNReal) = a.zipChart t (d.run ((0 : I) : ℝ))
      rw [Icc.coe_one, mul_one, Real.toNNReal_coe, Icc.coe_zero, hd0, hZ0]
    · have hm2 : 2 * (u : ℝ) ∈ I := ⟨by linarith [u.2.1], by linarith⟩
      rw [projIcc_of_mem _ hm2]
      exact hF1 u hu
    · have hm2 : 2 * (u : ℝ) - 1 ∈ I := ⟨by linarith, by linarith [u.2.2]⟩
      rw [projIcc_of_mem _ hm2]
      exact hF2 u hu
  have f0 : F 0 = pt 0 := by rw [hF1 0 (by norm_num)]; simp [ha.1.1.1]
  have f1 : F 1 = pole := by rw [hF2 1 (by norm_num), show (2:ℝ) * 1 - 1 = 1 by norm_num, hd1, hZi]
  obtain ⟨φ, K⟩ := N43_4Fin.exists_clock hFc ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, by rw [f0, f1]; exact OnePoint.coe_ne_infty _⟩
  rw [← hpF] at K
  have hh : (1 / 2 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  have hmid : φ (1 / 2) = Φ t := by
    have h1 : φ (1 / 2) < 1 := lt_of_le_of_ne (K.mem hh).2 fun e => by
      have h2 := K.run _ hh
      have h3 := K.run 1 ⟨zero_le_one, le_rfl⟩
      rw [K.one, f1] at h3
      rw [e, h3, hF1 _ le_rfl] at h2
      exact OnePoint.coe_ne_infty _ h2.symm
    obtain ⟨r, hr⟩ := C.surj _ ⟨(K.mem hh).1, h1⟩
    rw [← hr, past_inj C ha (r := r) (t := t)]
    have h2 : pt '' (a.η '' Icc 0 r) = pt '' (a.η '' Icc 0 t) := by
      have h3 := K.image (a := 0) (b := 1 / 2) le_rfl (by norm_num) (by norm_num)
      rw [K.zero, ← hr] at h3
      rw [← C.past, Pst, h3]
      ext y
      constructor
      · rintro ⟨u, hu, rfl⟩
        refine ⟨_, ⟨((t : ℝ) * (2 * u)).toNNReal, ⟨zero_le, ?_⟩, rfl⟩, (hF1 u hu.2).symm⟩
        rw [Real.toNNReal_le_iff_le_coe]
        nlinarith [hu.1, hu.2, t.coe_nonneg]
      · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
        have ht' : (0:ℝ) < t := ht
        have hs' : (s : ℝ) ≤ t := hs.2
        have h4 : (s:ℝ) / t ≤ 1 := (div_le_one ht').2 hs'
        have h5 : (0:ℝ) ≤ s / t := div_nonneg s.2 t.2
        refine ⟨s / t / 2, ⟨by linarith, by linarith⟩, ?_⟩
        rw [hF1 _ (by linarith), show (t : ℝ) * (2 * (s / t / 2)) = s by field_simp, Real.toNNReal_coe]
    exact (OnePoint.coe_injective (X := ℂ)).image_injective h2
  have ha' : ∀ x ∈ I, (1 + x) / 2 ∈ I := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hrun : ∀ x ∈ I, a.path.run (φ ((1 + x) / 2)) = a.zipChart t (d.run x) := fun x hx => by
    rw [K.run _ (ha' x hx), hF2 _ (by linarith [hx.1])]; congr 2; ring
  refine ⟨Φ, fun x => φ ((1 + x) / 2), C, (K.cont.comp (by fun_prop)).continuousOn, fun x hx y hy hxy => ?_, ?_, ?_, hrun⟩
  · refine lt_of_le_of_ne (K.mono (by linarith)) fun e => ?_
    obtain ⟨z, hz, hne⟩ := zip_live ha ht hd hc.2.2 hx hy hxy
    refine hne ?_
    have hz' : z ∈ I := ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩
    rw [← hrun z hz', ← hrun x hx]
    congr 1
    exact le_antisymm ((K.mono (by linarith [hz.2])).trans (le_of_eq e.symm)) (K.mono (by linarith [hz.1]))
  · show φ ((1 + 0) / 2) = _
    rw [add_zero, hmid]
  · show φ ((1 + 1) / 2) = _
    rw [show ((1:ℝ) + 1) / 2 = 1 by norm_num, K.one]

end IGBlueprint.Lib.N37_4Fin.Eph
