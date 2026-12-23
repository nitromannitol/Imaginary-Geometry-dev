import IGBlueprint.Lib.N64_4FinLoc
import IGBlueprint.Lib.N62_7FinClo
import IGBlueprint.Lib.N65_3FinRul

/-!
# Node 65.3: the stem in the lifted bank

`sync`: two lifts of one curve with the same end agree at equal times of the curve. `stem_time`: if there is one chord only, the bank follows the
stem in the cover up to a time `t₀`; there it is at the first contact of the landing.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N64_4Fin
open IGBlueprint.Lib.N62_7Fin (place_facts)
open IGBlueprint.Lib.N62_7Fin (Clocked exists_clocked LogLift Slit yc yc_sign lm lm_zero lm_pos lm_cover)
open IGBlueprint.Lib.N60_3Fin (cat cat_l cat_r)

variable {z : ℂ} {c : Curve} {F G : ℝ → Sph}

theorem clock_pos (hz : z ∈ H) (h : Lft z c F) (h0 : F 0 = pt 0) {φ : ℝ → ℝ} (hφ : Clocked (fun s => coverOut (-z⁻¹) (F s)) φ) {s : ℝ}
    (hs : s ∈ Ioc (0:ℝ) 1) : 0 < φ s := by
  have hs' : s ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self hs
  refine lt_of_le_of_ne (hφ.maps hs').1 fun e => h.ne s hs ?_
  rw [← h0]
  exact h.fib hz hφ ⟨le_rfl, zero_le_one⟩ hs' hs.1.le (by rw [hφ.zero]; exact e)

theorem descend_at (hz : z ∈ H) (h : Lft z c F) (h0 : F 0 = pt 0) {φ : ℝ → ℝ} (hφ : Clocked (fun s => coverOut (-z⁻¹) (F s)) φ) {F' : ℝ → Sph}
    (a1 : ContinuousOn F' (Icc 0 1)) (a2 : ∀ t ∈ Icc (0:ℝ) 1, coverOut (-z⁻¹) (F' t) = c.run t) (a3 : ∀ t ∈ Ioc (0:ℝ) 1, F' t ≠ pt 0)
    (a4 : F' 1 = F 1) : ∀ s ∈ Ioc (0:ℝ) 1, F s = F' (φ s) := by
  have m : MapsTo φ (Ioc 0 1) (Ioc 0 1) := fun s hs => ⟨clock_pos hz h h0 hφ hs, (hφ.maps (Ioc_subset_Icc_self hs)).2⟩
  refine lift_eq hz isPreconnected_Ioc (h.cont.mono Ioc_subset_Icc_self) ((a1.mono Ioc_subset_Icc_self).comp (hφ.cont.mono Ioc_subset_Icc_self) m)
    h.ne (fun s hs => a3 _ (m hs)) (fun s hs => ?_) (a := 1) ⟨one_pos, le_rfl⟩ (by rw [← a4]; show _ = F' (φ 1); rw [hφ.one])
  have h1 := hφ.run s (Ioc_subset_Icc_self hs)
  rw [← h.eq] at h1
  show _ = coverOut (-z⁻¹) (F' (φ s))
  rw [a2 _ (Ioc_subset_Icc_self (m hs)), h1]

/-- **Two lifts of one curve with the same end agree at equal times of the curve.** -/
theorem sync (hz : z ∈ H) (h : Lft z c F) (h' : Lft z c G) (e : F 1 = G 1) (h0 : F 0 = pt 0) (h0' : G 0 = pt 0) {φ ψ : ℝ → ℝ}
    (hφ : Clocked (fun s => coverOut (-z⁻¹) (F s)) φ) (hψ : Clocked (fun s => coverOut (-z⁻¹) (G s)) ψ) {s t : ℝ} (hs : s ∈ Ioc (0:ℝ) 1)
    (ht : t ∈ Ioc (0:ℝ) 1) (hst : φ s = ψ t) : F s = G t := by
  obtain ⟨F', a1, a2, a3, a4, -⟩ := h.descend hz
  obtain ⟨G', b1, b2, b3, b4, -⟩ := h'.descend hz
  have h1 : ∀ s ∈ Ioc (0:ℝ) 1, F' s = G' s := lift_eq hz isPreconnected_Ioc (a1.mono Ioc_subset_Icc_self) (b1.mono Ioc_subset_Icc_self) a3 b3
    (fun s hs => (a2 s (Ioc_subset_Icc_self hs)).trans (b2 s (Ioc_subset_Icc_self hs)).symm) (a := 1) ⟨one_pos, le_rfl⟩ (a4.trans (e.trans b4.symm))
  rw [descend_at hz h h0 hφ a1 a2 a3 a4 s hs, descend_at hz h' h0' hψ b1 b2 b3 b4 t ht, ← hst]
  exact h1 _ ⟨clock_pos hz h h0 hφ hs, (hφ.maps (Ioc_subset_Icc_self hs)).2⟩

/-- The stem is constant on no interval. -/
theorem stem_nc {A : Curve} {T : ℝ → ℂ} (hT : LogLift z A T) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) : ∃ c ∈ Icc a b, A.run c ≠ A.run a := by
  obtain ⟨a', h1, h2⟩ := exists_between hab
  obtain ⟨c, hc, hn⟩ := hT.nonconst (ha.trans_lt h1) h2 hb
  by_cases h3 : A.run c = A.run a
  · exact ⟨a', ⟨h1.le, h2.le⟩, fun h4 => hn (h3.trans h4.symm)⟩
  · exact ⟨c, ⟨h1.le.trans hc.1, hc.2⟩, h3⟩

/-- **The bank follows the stem up to its first contact**, if there is one chord only. -/
theorem stem_time {K : ℝ} {s e : Side} {a : Arrival} {Z : Curve} (h : N64_4Fin.Known K s e a Z) (h0 : a.turns = 0) :
    ∃ t₀ ∈ Ioc (0:ℝ) 1, ∃ v₀ : ℝ, Z.run t₀ = realPt v₀ ∧ 0 < a.chosen.sign*v₀ ∧ realPt v₀ ∈ Z.trace ∧ coverOut (-a.z⁻¹) (realPt v₀) = realPt a.x ∧
      (∀ v : ℝ, 0 < a.chosen.sign*v → realPt v ∈ Z.trace → |v₀| ≤ |v|) ∧
      ∃ σ : ℝ → ℝ, ContinuousOn σ (Icc 0 t₀) ∧ StrictMonoOn σ (Icc 0 t₀) ∧ σ t₀ = 1 ∧ MapsTo σ (Icc 0 t₀) (Icc 0 1) ∧
        ∀ t ∈ Icc 0 t₀, coverOut (-a.z⁻¹) (Z.run t) = a.stem.run (σ t) := by
  obtain ⟨T, hT⟩ := h.lift
  obtain ⟨Λ, c1, c2, c3, c4, c5, c6⟩ := exists_angle h.slit hT
  have A : Ang a Λ := ⟨c1, c2, c3, c4, c5, c6⟩
  have S := h.slit
  have hz := S.seed
  have h00 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h01 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the lift
  obtain ⟨m, l1, l2⟩ := stem_lft h A hT
  have ez : lm T m 1 = V a Λ 0 0 := l2.trans (ite_eq_left (Nat.zero_le _))
  set F : ℝ → Sph := cat (lm T m) (V a Λ 0) with hF
  have f1 : Lft a.z (Z.map (coverOut (-a.z⁻¹))) F := by
    rw [h.comp]
    unfold N62_7Fin.completed
    rw [h0]
    exact l1.join (V_lft h A (Nat.zero_le _)) ez
  have f2 : Lft a.z (Z.map (coverOut (-a.z⁻¹))) Z.run := ⟨(N17_2Window.continuous_run Z).continuousOn, h.proj, rfl, fun t ht e => by
    have := h.arm.simple ⟨ht.1.le, ht.2⟩ ⟨le_rfl, zero_le_one⟩ (e.trans h.arm.start.symm)
    exact ht.1.ne' this⟩
  have f3 : F 1 = Z.run 1 := by
    rw [hF, cat_one, V_glue h A (Nat.zero_le _)]; unfold Ed; rw [ite_eq_right (by omega)]; exact h.arm.finish.symm
  have f0 : F 0 = pt 0 := by rw [hF, cat_l _ _ (by norm_num), mul_zero, lm_zero]
  have hF2 : ∀ s ∈ Icc (0:ℝ) 1, F (s / 2) = lm T m s := fun s hs => by
    rw [hF, cat_l _ _ (by linarith [hs.2])]; congr 1; ring
  obtain ⟨φ, hφ⟩ := exists_clocked f1.proj
  obtain ⟨ψ, hψ⟩ := exists_clocked f2.proj
  -- the clock of the stem
  have half : ∀ s ∈ Icc (0:ℝ) 1, s / 2 ∈ Icc (0:ℝ) 1 := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hφr : ∀ s ∈ Icc (0:ℝ) 1, (Z.map (coverOut (-a.z⁻¹))).run (φ (s / 2)) = a.stem.run s := fun s hs => by
    have h1 := hφ.run _ (half s hs)
    rw [← f1.eq] at h1
    rw [h1, hF2 s hs, lm_cover S hT _ hs]
  have hφc : ContinuousOn (fun s => φ (s / 2)) (Icc 0 1) := hφ.cont.comp (by fun_prop) half
  have hφm : StrictMonoOn (fun s => φ (s / 2)) (Icc 0 1) := fun x hx y hy hxy => by
    refine lt_of_le_of_ne (hφ.mono (half x hx) (half y hy) (by linarith)) fun e => ?_
    obtain ⟨v, hv, hn⟩ := stem_nc hT x y hx.1 hxy hy.2
    have hvI : v ∈ Icc (0:ℝ) 1 := ⟨hx.1.trans hv.1, hv.2.trans hy.2⟩
    have e2 : φ (v / 2) = φ (x / 2) := le_antisymm ((hφ.mono (half v hvI) (half y hy) (by linarith [hv.2])).trans e.ge)
      (hφ.mono (half x hx) (half v hvI) (by linarith [hv.1]))
    exact hn (by rw [← hφr v hvI, ← hφr x hx, e2])
  obtain ⟨κ, k1, k2, -, k4, k5⟩ := inv_clock zero_le_one hφc hφm
  simp only [zero_div, hφ.zero] at k1 k2 k5
  -- the time
  have ht1 : φ (1 / 2) ∈ Icc (0:ℝ) 1 := hφ.maps ⟨by norm_num, by norm_num⟩
  obtain ⟨t₀, ht₀, e0⟩ := hψ.surj ht1
  have ht0 : 0 < t₀ := lt_of_le_of_ne ht₀.1 fun e => by
    rw [← e, hψ.zero] at e0
    exact (clock_pos hz f1 f0 hφ (s := 1 / 2) ⟨by norm_num, by norm_num⟩).ne e0
  have hψs : StrictMonoOn ψ (Icc 0 1) := fun x hx y hy hxy => by
    refine lt_of_le_of_ne (hψ.mono hx hy hxy.le) fun e => hxy.ne' (h.arm.simple hy hx ?_)
    exact f2.fib hz hψ hx hy hxy.le e
  have hsub : ∀ t ∈ Icc 0 t₀, t ∈ Icc (0:ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans ht₀.2⟩
  have hψm : MapsTo ψ (Icc 0 t₀) (Icc 0 (φ (1 / 2))) := fun t ht => ⟨(hψ.maps (hsub t ht)).1, e0 ▸ hψ.mono (hsub t ht) ht₀ ht.2⟩
  have hrun : Z.run t₀ = V a Λ 0 0 := by
    rw [← ez, ← hF2 1 h01]
    exact (sync hz f1 f2 f3 f0 h.arm.start hφ hψ (s := 1 / 2) (t := t₀) ⟨by norm_num, by norm_num⟩ ⟨ht0, ht₀.2⟩ e0.symm).symm
  -- the landing point
  have h5 := yc_sign S
  set τ := a.chosen.sign with hτ
  set y₀ := yc a.seam a.port a.chosen with hy₀
  have hy0 : y₀ ∈ Icc (yR a) (yL a) ∧ τ*y₀ < 0 ∧ ∀ y ∈ Icc (yR a) (yL a), y = y₀ ∨ τ*y₀ < τ*y := by
    rcases hc : a.chosen with _ | _
    · have e1 : y₀ = yL a := by rw [hy₀, hc]
      rw [hτ, hc, e1]
      refine ⟨⟨(h5.1.trans h5.2).le, le_rfl⟩, by simp only [Side.sign]; linarith [h5.2], fun y hy => ?_⟩
      rcases hy.2.eq_or_lt with h6 | h6
      · exact .inl h6
      · right; simp only [Side.sign]; linarith
    · have e1 : y₀ = yR a := by rw [hy₀, hc]
      rw [hτ, hc, e1]
      refine ⟨⟨le_rfl, (h5.1.trans h5.2).le⟩, by simp only [Side.sign]; linarith [h5.1], fun y hy => ?_⟩
      rcases hy.1.eq_or_lt with h6 | h6
      · exact .inl h6.symm
      · right; simp only [Side.sign]; linarith
  obtain ⟨m1, m2, m3⟩ := hy0
  have hl := (ang_facts S A m1).2.2.2 m2
  have h0' : (Λ (y₀ : ℂ)).im ≠ 0 := fun e => by rw [e] at hl; simp at hl
  obtain ⟨n1, n2⟩ := contact' h A h00 m1 (by rw [en_zero h le_rfl]; exact yo_port h _) h0'
  rw [h0] at n1
  refine ⟨t₀, ⟨ht0, ht₀.2⟩, _, hrun.trans n1, ?_, n2, ?_, fun v hv hvZ => ?_, κ ∘ ψ, ?_, ?_, ?_, ?_, fun t ht => ?_⟩
  · rw [sign_inv]; exact neg_pos.2 (inv_lt_zero.2 hl)
  · rw [← n1, V_proj h A (Nat.zero_le _) h00, show (slitChord a 0).run 0 = pt 0 from h.start _ (Nat.zero_le _)]
    exact (place_facts S a.chosen).2.1
  · have hv0 : v ≠ 0 := by rintro rfl; simp at hv
    obtain ⟨j, hj, s, hs, y, hy, hyo, hvy⟩ := contact h A hv0 hvZ
    have hj0 : j = a.turns := by omega
    have h2 : (mm a j : ℝ) = 0 := by rw [hj0]; unfold mm; cases a.chosen <;> simp [Side.select]
    rw [h2, zero_mul, add_zero] at hvy
    have h1 : τ*(-v⁻¹) < 0 := by rw [sign_inv]; exact neg_neg_of_pos (inv_pos.2 hv)
    rw [hvy] at h1
    have h3 : τ*(Λ (y₀:ℂ)).im ≤ τ*(Λ (y:ℂ)).im := by
      rcases m3 y hy with h6 | h6
      · rw [h6]
      · exact (ang_mono A m1 hy h6).le
    have h4 : v = -((Λ (y:ℂ)).im)⁻¹ := by rw [← hvy, inv_neg, inv_inv, neg_neg]
    have h6 : |(Λ (y:ℂ)).im| ≤ |(Λ (y₀:ℂ)).im| := by
      have a1 : ∀ t : ℝ, |τ*t| = |t| := fun t => by
        rcases sign_cases a.chosen with hc | hc <;> rw [hτ, hc] <;> simp
      rw [← a1, ← a1 (Λ (y₀:ℂ)).im, abs_of_neg h1, abs_of_neg hl]; linarith
    rw [h4, abs_neg, abs_neg, abs_inv, abs_inv]
    have h7 : 0 < |(Λ (y:ℂ)).im| := abs_pos.2 fun e => by rw [e] at h1; simp at h1
    exact (inv_le_inv₀ (h7.trans_le h6) h7).2 h6
  · exact k1.comp (hψ.cont.mono hsub) hψm
  · exact k2.comp (hψs.mono hsub) hψm
  · show κ (ψ t₀) = 1
    rw [e0]; exact k4
  · exact fun t ht => (k5 _ (hψm ht)).1
  · have h1 := hψ.run t (hsub t ht)
    rw [← f2.eq] at h1
    rw [← h1]
    have h2 := k5 _ (hψm ht)
    show _ = a.stem.run (κ (ψ t))
    rw [← hφr _ h2.1, h2.2]

end IGBlueprint.Lib.N65_3Fin
