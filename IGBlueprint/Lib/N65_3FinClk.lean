import IGBlueprint.Lib.N65_3FinRul
import IGBlueprint.Lib.N43_2FinCls
import IGBlueprint.Lib.N51_3FinEvn
import IGBlueprint.Lib.N47_3FinNec
import IGBlueprint.Lib.N62_7FinGeo
import IGBlueprint.Lib.N43_3FinSliCrv

/-!
# Node 65.3: clocks along a ray and along the banks of a slit

`prefix_ride`: a strict prefix of the curve of a path is followed by the path. `bank_clock`: the bank of a slit from the seam to a corner is
followed by the stem.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N30_1PrefixParts (prefixParam)
open IGBlueprint.Lib.N62_7Fin (Slit Clocked exists_clocked)

local notation "I" => unitInterval

/-- **A strict prefix of the curve of a path is followed by the path**, if the path is constant on no interval. -/
theorem prefix_ride {β : ℝ → ℂ} {z : ℂ} {T : ℝ} (hβ : N43_1Fin.Trk β z T) (hi : ∀ a b : ℝ, a < b → b ≤ T → ∃ c ∈ Icc a b, β c ≠ β a) {A : Curve}
    (hA : A.StrictPrefix hβ.crv) (hne : ∃ t ∈ I, A.run t ≠ A.run 0) :
    ∃ μ : ℝ → ℝ, ContinuousOn μ (Ioc 0 1) ∧ StrictMonoOn μ (Ioc 0 1) ∧ ∀ t ∈ Ioc (0:ℝ) 1, μ t < T ∧ A.run t = pt (β (μ t)) := by
  obtain ⟨u, hu, rfl⟩ := N51_3Fin.strict_piece hA
  have hu0 : 0 < u := lt_of_le_of_ne hu.1 fun e => by
    obtain ⟨t, ht, hn⟩ := hne
    refine hn ?_
    rw [N17_1Fin.part_run _ ⟨hu.1, hu.2.le⟩ ht, N17_1Fin.part_run _ ⟨hu.1, hu.2.le⟩ ⟨le_rfl, zero_le_one⟩, ← e]; simp
  have hP : ∀ x, 0 < x → prefixParam β z T x = β (T + Real.log x) := fun x hx => by unfold prefixParam; rw [ite_eq_right (not_le.2 hx)]
  obtain ⟨χ, hχ⟩ := N47_3Fin.trk_clk hβ
  have hχs : StrictMonoOn χ I := fun x hx y hy hxy => (hχ.mono hxy.le).lt_of_ne fun e => by
    obtain ⟨v, hv1, hv2⟩ := exists_between hxy
    have hv0 : 0 < v := hx.1.trans_lt hv1
    have hy0 : 0 < y := hv0.trans hv2
    have hcon : ∀ w ∈ Icc v y, pt (prefixParam β z T w) = hβ.crv.run (χ x) := fun w hw => by
      have h1 : χ w = χ x := le_antisymm (e ▸ hχ.mono hw.2) (hχ.mono (hv1.le.trans hw.1))
      rw [← hχ.run w ⟨hv0.le.trans hw.1, hw.2.trans hy.2⟩, h1]
    obtain ⟨c, hc, hn⟩ := hi (T + Real.log v) (T + Real.log y) (by linarith [Real.log_lt_log hv0 hv2]) (by linarith [Real.log_nonpos hy.1 hy.2])
    have e1 : prefixParam β z T (Real.exp (c - T)) = β c := by rw [hP _ (Real.exp_pos _), Real.log_exp]; congr 1; ring
    have hm : Real.exp (c - T) ∈ Icc v y := ⟨(Real.log_le_iff_le_exp hv0).1 (by linarith [hc.1]), (Real.le_log_iff_exp_le hy0).1 (by linarith [hc.2])⟩
    refine hn (OnePoint.coe_injective ?_)
    show pt (β c) = pt (β (T + Real.log v))
    rw [← e1, ← hP v hv0, hcon _ hm, hcon v ⟨le_rfl, hv2.le⟩]
  obtain ⟨κ, k1, k2, k3, k4, k5⟩ := inv_clock zero_le_one hχ.cont.continuousOn hχs
  rw [hχ.zero, hχ.one] at k1 k2 k5
  rw [hχ.zero] at k3
  rw [hχ.one] at k4
  have hm : ∀ t ∈ Ioc (0:ℝ) 1, u * t ∈ Ioo (0:ℝ) 1 := fun t ht => ⟨mul_pos hu0 ht.1, by nlinarith [hu.2, ht.2, ht.1]⟩
  have hκ : ∀ t ∈ Ioc (0:ℝ) 1, κ (u * t) ∈ Ioo (0:ℝ) 1 := fun t ht => by
    have h1 := hm t ht
    have h2 : u * t ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self h1
    exact ⟨by rw [← k3]; exact k2 ⟨le_rfl, zero_le_one⟩ h2 h1.1, by rw [← k4]; exact k2 h2 ⟨zero_le_one, le_rfl⟩ h1.2⟩
  refine ⟨fun t => T + Real.log (κ (u * t)), ?_, fun x hx y hy hxy => ?_, fun t ht => ⟨?_, ?_⟩⟩
  · refine continuousOn_const.add (ContinuousOn.log (k1.comp (by fun_prop) fun t ht => Ioo_subset_Icc_self (hm t ht)) fun t ht => (hκ t ht).1.ne')
  · have := Real.log_lt_log (hκ x hx).1 (k2 (Ioo_subset_Icc_self (hm x hx)) (Ioo_subset_Icc_self (hm y hy)) (by nlinarith))
    simp only; linarith
  · linarith [Real.log_neg (hκ t ht).1 (hκ t ht).2]
  · have h2 := Ioo_subset_Icc_self (hm t ht)
    rw [N17_1Fin.part_run _ ⟨hu.1, hu.2.le⟩ (Ioc_subset_Icc_self ht), ← hP _ (hκ t ht).1, ← hχ.run _ (Ioo_subset_Icc_self (hκ t ht)), (k5 _ h2).2]

/-- **The stem follows the bank from the seam to a corner.** -/
theorem bank_clock {A : Curve} {z : ℂ} {x : ℝ} {e : Side → ℝ} {p : ℝ} (S : Slit A z x e p)
    (hA : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ c ∈ Icc a b, A.run c ≠ A.run a) (s : Side) :
    ∃ σ : ℝ → ℝ, ContinuousOn σ I ∧ StrictMonoOn σ I ∧ MapsTo σ I I ∧ σ 1 = 1 ∧ ∀ m ∈ I, A.run (σ m) = A.hydroChart (realPt (p + m * (e s - p))) := by
  have hpe : e s ≠ p := by have := S.mid; cases s; exacts [this.1.ne, this.2.ne']
  have hseg : ∀ m ∈ Ioo (0:ℝ) 1, p + m * (e s - p) ∈ uIoo p (e s) := fun m hm => by
    rcases lt_or_gt_of_ne hpe with h | h
    · rw [uIoo_of_gt h]; constructor <;> nlinarith [hm.1, hm.2]
    · rw [uIoo_of_lt h]; constructor <;> nlinarith [hm.1, hm.2]
  have hreal : ∀ y : ℝ, realPt y ∈ closure half := fun y => frontier_subset_closure (N47_2Fin.realPt_front y)
  have hcl : ContinuousOn A.hydroChart (realPt '' univ) := by
    rintro _ ⟨v, -, rfl⟩
    have h1 : ContinuousOn A.hydroChart (closure half) := S.contF
    exact (h1 _ (hreal v)).mono (by rintro _ ⟨w, -, rfl⟩; exact hreal w)
  have hlc : Continuous fun m : ℝ => realPt (p + m * (e s - p)) := OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))
  obtain ⟨ψ, hψ⟩ := exists_clocked (F := fun m => realPt (p + m * (e s - p))) hlc.continuousOn
  obtain ⟨q, hq, hqe⟩ := S.bank s
  have htr : (linePiece p (e s)).trace ⊆ realPt '' univ := by rw [N62_7Fin.Slit.line_trace]; exact image_mono (subset_univ _)
  have hmapc : ContinuousOn (fun m => A.hydroChart (realPt (p + m * (e s - p)))) I :=
    hcl.comp hlc.continuousOn fun m _ => ⟨_, trivial, rfl⟩
  have hinj : ∀ m ∈ Ioo (0:ℝ) 1, ∀ m' ∈ Ioo (0:ℝ) 1, A.hydroChart (realPt (p + m * (e s - p))) = A.hydroChart (realPt (p + m' * (e s - p))) → m = m' :=
    fun m hm m' hm' h => by
      have h1 := N43_3Fin.realPt_injective (S.inj s ⟨_, hseg m hm, rfl⟩ ⟨_, hseg m' hm', rfl⟩ h)
      exact mul_right_cancel₀ (sub_ne_zero.2 hpe) (by linarith)
  have hq1 : q < 1 := by
    refine lt_of_le_of_ne hq.2 fun h1 => ?_
    subst h1
    have h2 : ∀ y ∈ ((linePiece p (e s)).map A.hydroChart).trace, y = A.run 1 := fun y hy => by
      rw [← hqe, N60_4Fin.part_tr _ zero_le_one le_rfl le_rfl, Icc_self, image_singleton] at hy; exact hy
    have h3 : ∀ m ∈ Ioo (0:ℝ) 1, A.hydroChart (realPt (p + m * (e s - p))) = A.run 1 := fun m hm => h2 _ (by
      rw [N4_1.trace_map_compact (N19_2.isCompact_trace _) Subset.rfl (hcl.mono htr), N62_7Fin.Slit.line_trace]
      exact ⟨_, ⟨_, Ioo_subset_Icc_self (hseg m hm), rfl⟩, rfl⟩)
    have := hinj (1/3) ⟨by norm_num, by norm_num⟩ (2/3) ⟨by norm_num, by norm_num⟩ ((h3 _ ⟨by norm_num, by norm_num⟩).trans (h3 _ ⟨by norm_num, by norm_num⟩).symm)
    norm_num at this
  obtain ⟨f, f1, f2, f3, f4, f5⟩ := image_clock' (W := linePiece p (e s)) (F := A) (Φ := A.hydroChart) (t := 0) (p := q) ⟨le_rfl, one_pos⟩ ⟨hq.1, hq1⟩
    (hcl.mono htr) hA (by rw [N1_1.part_zero_one]; exact hqe.symm)
  have hrun : ∀ m ∈ I, A.run (f (ψ m)) = A.hydroChart (realPt (p + m * (e s - p))) := fun m hm => by
    rw [f5 _ (hψ.maps hm)]
    exact congrArg _ (hψ.run m hm)
  have hmono : MonotoneOn (f ∘ ψ) I := f2.comp hψ.mono hψ.maps
  have hm : MapsTo (f ∘ ψ) I I := fun m hm => by
    have h1 := hψ.maps hm
    exact ⟨hq.1.trans (f3 ▸ f2 ⟨le_rfl, zero_le_one⟩ h1 h1.1), f4 ▸ f2 h1 ⟨zero_le_one, le_rfl⟩ h1.2⟩
  refine ⟨f ∘ ψ, f1.comp hψ.cont hψ.maps, fun a ha b hb hab => lt_of_le_of_ne (hmono ha hb hab.le) fun e' => ?_, hm, ?_, hrun⟩
  · obtain ⟨c, hc1, hc2⟩ := exists_between hab
    obtain ⟨c', hc3, hc4⟩ := exists_between hc2
    have hcI : c ∈ Ioo (0:ℝ) 1 := ⟨ha.1.trans_lt hc1, hc2.trans_le hb.2⟩
    have hcI' : c' ∈ Ioo (0:ℝ) 1 := ⟨hcI.1.trans hc3, hc4.trans_le hb.2⟩
    have hs : ∀ c ∈ Ioo a b, c ∈ Ioo (0:ℝ) 1 → (f ∘ ψ) c = (f ∘ ψ) a := fun c hc hcI =>
      le_antisymm (e' ▸ hmono (Ioo_subset_Icc_self hcI) hb hc.2.le) (hmono ha (Ioo_subset_Icc_self hcI) hc.1.le)
    refine hc3.ne (hinj c hcI c' hcI' ?_)
    rw [← hrun c (Ioo_subset_Icc_self hcI), ← hrun c' (Ioo_subset_Icc_self hcI')]
    have h1 := hs c ⟨hc1, hc2⟩ hcI
    have h2 := hs c' ⟨hc1.trans hc3, hc4⟩ hcI'
    exact congrArg A.run (h1.trans h2.symm)
  · show f (ψ 1) = 1
    rw [hψ.one]; exact f4

end IGBlueprint.Lib.N65_3Fin
