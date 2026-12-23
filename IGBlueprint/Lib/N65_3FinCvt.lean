import IGBlueprint.Lib.N65_3FinSyn
import IGBlueprint.Lib.N65_3FinCom

/-!
# Node 65.3: the bank follows the last chord into its first far contact

`chord_time`: on the times at which the last chord is in the half-plane the bank in the cover is the lift of the copy of the chord, and `chord_foot`: the
first far contact of the last chord is the contact of the bank next to the seed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N64_4Fin
open IGBlueprint.Lib.N62_7Fin (place_facts Clocked exists_clocked LogLift Slit yc yc_sign lm lm_zero)
open IGBlueprint.Lib.N60_3Fin (cat cat_l cat_r)

variable {K : ℝ} {s e : Side} {a : Arrival} {Z : Curve} {Λ : ℂ → ℂ}

theorem place_half (S : Slit a.stem a.z a.x a.port a.seam) : InjOn (a.place a.chosen) half :=
  (place_facts S a.chosen).2.2.2 half subset_closure (fun y _ h => Slit.real_notMem_half y h) (.inl fun h => Slit.real_notMem_half 0 (by
    rwa [show realPt 0 = pt 0 by unfold realPt; rw [Complex.ofReal_zero]]))

theorem chord_time (h : N64_4Fin.Known K s e a Z) (A : Ang a Λ) (hs : (slitChord a a.turns).Simple) {s₀ t₀ : ℝ} (hs₀ : 0 < s₀) (hst : s₀ < t₀) (ht₀ : t₀ ≤ 1)
    (hin : ∀ t ∈ Ico s₀ t₀, (slitChord a a.turns).run t ∈ half) :
    ∃ t₁ ∈ Ioc (0:ℝ) 1, ∃ p ∈ Ico (0:ℝ) t₁, ∃ κ : ℝ → ℝ, ContinuousOn κ (Icc p t₁) ∧ StrictMonoOn κ (Icc p t₁) ∧ κ p = s₀ ∧ κ t₁ = t₀ ∧
      ∀ t ∈ Icc p t₁, κ t ∈ Icc s₀ t₀ ∧ Z.run t = V a Λ a.turns (κ t) := by
  obtain ⟨T, hT⟩ := h.lift
  have S := h.slit
  have hz := S.seed
  set N := a.turns with hN
  obtain ⟨m, l1, l2⟩ := stem_lft h A hT
  obtain ⟨F₀, g1, g2, -⟩ := comp_lft h A l1 l2 N (by omega)
  have ez : F₀ 1 = V a Λ N 0 := g2.trans (ite_eq_left le_rfl)
  set F : ℝ → Sph := cat F₀ (V a Λ N) with hF
  have f1 : Lft a.z (Z.map (coverOut (-a.z⁻¹))) F := by
    rw [h.comp]
    unfold N62_7Fin.completed
    rw [List.range_succ, List.map_append, List.foldl_append]
    exact g1.join (V_lft h A le_rfl) ez
  have f2 : Lft a.z (Z.map (coverOut (-a.z⁻¹))) Z.run := ⟨(N17_2Window.continuous_run Z).continuousOn, h.proj, rfl, fun t ht e => by
    have := h.arm.simple ⟨ht.1.le, ht.2⟩ ⟨le_rfl, zero_le_one⟩ (e.trans h.arm.start.symm)
    exact ht.1.ne' this⟩
  have f3 : F 1 = Z.run 1 := by
    rw [hF, cat_one, V_glue h A le_rfl]; unfold Ed; rw [ite_eq_right (by omega)]; exact h.arm.finish.symm
  have f0 : F 0 = pt 0 := by
    have h1 : pt 0 ∈ F '' Icc 0 1 := by
      rw [f1.unique hz f2 f3]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, h.arm.start⟩
    obtain ⟨r, hr, e⟩ := h1
    rcases hr.1.eq_or_lt with h2 | h2
    · rw [h2]; exact e
    · exact absurd e (f1.ne r ⟨h2, hr.2⟩)
  have hFr : ∀ r ∈ Icc s₀ t₀, (1 + r) / 2 ∈ Ioc (0:ℝ) 1 ∧ F ((1 + r) / 2) = V a Λ N r := fun r hr => by
    refine ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, ?_⟩
    rw [hF, cat_r _ _ (by linarith [hr.1])]; congr 1; ring
  obtain ⟨φ, hφ⟩ := exists_clocked f1.proj
  obtain ⟨ψ, hψ⟩ := exists_clocked f2.proj
  have hI : ∀ r ∈ Icc s₀ t₀, r ∈ Icc (0:ℝ) 1 := fun r hr => ⟨hs₀.le.trans hr.1, hr.2.trans ht₀⟩
  set χ : ℝ → ℝ := fun r => φ ((1 + r) / 2) with hχ
  have hχc : ContinuousOn χ (Icc s₀ t₀) := hφ.cont.comp (by fun_prop) fun r hr => Ioc_subset_Icc_self (hFr r hr).1
  have hχm : StrictMonoOn χ (Icc s₀ t₀) := fun x hx y hy hxy => by
    have mx := Ioc_subset_Icc_self (hFr x hx).1
    have my := Ioc_subset_Icc_self (hFr y hy).1
    refine lt_of_le_of_ne (hφ.mono mx my (by linarith)) fun e => ?_
    have hv : (x + y) / 2 ∈ Icc s₀ t₀ := ⟨by linarith [hx.1], by linarith [hy.2]⟩
    have mv := Ioc_subset_Icc_self (hFr _ hv).1
    have e2 : φ ((1 + x) / 2) = φ ((1 + (x + y) / 2) / 2) := le_antisymm (hφ.mono mx mv (by linarith)) ((hφ.mono mv my (by linarith)).trans (le_of_eq e.symm))
    have h1 := f1.fib hz hφ mx mv (by linarith) e2
    rw [(hFr _ hv).2, (hFr x hx).2] at h1
    have h2 := congrArg (coverOut (-a.z⁻¹)) h1
    rw [V_proj h A le_rfl (hI _ hv), V_proj h A le_rfl (hI x hx)] at h2
    have h3 := place_half S (hin _ ⟨hv.1, by linarith [hy.2]⟩) (hin x ⟨hx.1, hxy.trans_le hy.2⟩) h2
    have h4 := hs (hI _ hv) (hI x hx) h3
    linarith
  obtain ⟨κ, k1, k2, k3, k4, k5⟩ := inv_clock hst.le hχc hχm
  have ms : s₀ ∈ Icc s₀ t₀ := ⟨le_rfl, hst.le⟩
  have mt : t₀ ∈ Icc s₀ t₀ := ⟨hst.le, le_rfl⟩
  have hχI : ∀ r ∈ Icc s₀ t₀, χ r ∈ Icc (0:ℝ) 1 := fun r hr => hφ.maps (Ioc_subset_Icc_self (hFr r hr).1)
  obtain ⟨t₁, ht₁, e1⟩ := hψ.surj (hχI _ mt)
  obtain ⟨p, hp, e0⟩ := hψ.surj (hχI _ ms)
  have hχ0 : 0 < χ s₀ := clock_pos hz f1 f0 hφ (hFr _ ms).1
  have hp0 : 0 < p := lt_of_le_of_ne hp.1 fun e => by
    rw [← e, hψ.zero] at e0; exact hχ0.ne e0
  have hψs : StrictMonoOn ψ (Icc 0 1) := fun x hx y hy hxy => by
    refine lt_of_le_of_ne (hψ.mono hx hy hxy.le) fun e => hxy.ne' (h.arm.simple hy hx ?_)
    exact f2.fib hz hψ hx hy hxy.le e
  have hpt : p < t₁ := (hψs.lt_iff_lt hp ht₁).1 (by rw [e0, e1]; exact hχm ms mt hst)
  have hsub : ∀ t ∈ Icc p t₁, t ∈ Icc (0:ℝ) 1 := fun t ht => ⟨hp.1.trans ht.1, ht.2.trans ht₁.2⟩
  have hψm : MapsTo ψ (Icc p t₁) (Icc (χ s₀) (χ t₀)) := fun t ht => ⟨e0 ▸ hψ.mono hp (hsub t ht) ht.1, e1 ▸ hψ.mono (hsub t ht) ht₁ ht.2⟩
  refine ⟨t₁, ⟨hp0.trans hpt, ht₁.2⟩, p, ⟨hp.1, hpt⟩, κ ∘ ψ, k1.comp (hψ.cont.mono hsub) hψm, k2.comp (hψs.mono hsub) hψm,
    (congrArg κ e0).trans k3, (congrArg κ e1).trans k4, fun t ht => ⟨(k5 _ (hψm ht)).1, ?_⟩⟩
  have h2 := k5 _ (hψm ht)
  show Z.run t = V a Λ N (κ (ψ t))
  rw [← (hFr _ h2.1).2]
  exact (sync hz f1 f2 f3 f0 h.arm.start hφ hψ (hFr _ h2.1).1 ⟨hp0.trans_le ht.1, (hsub t ht).2⟩ h2.2).symm

theorem lap_inj {u : ℂ} (hu : u ∈ H) {σ v v' : ℝ} (hσ : σ = 1 ∨ σ = -1) (hv : v ≠ 0) (hv' : v' ≠ 0) (h1 : σ * coverLap v ∈ Ioo (0:ℝ) 1)
    (h2 : σ * coverLap v' ∈ Ioo (0:ℝ) 1) (h : coverOut u (realPt v) = coverOut u (realPt v')) : v = v' := by
  have h3 : ∀ {v : ℝ}, v ≠ 0 → realPt v ≠ pt 0 := fun hv e => hv (by exact_mod_cast N62_8Fin.pt_inj e)
  have h4 := (N59_2Fin.coverOut_eq_iff hu (h3 hv) (h3 hv')).1 h
  unfold N59_2Fin.ex at h4
  have h5 : ∀ {v : ℝ}, v ≠ 0 → N59_2Fin.wc (realPt v) = ((2 * π * coverLap v : ℝ) : ℂ) := fun {v} hv => by
    rw [show realPt v = pt (v:ℂ) from rfl, N59_2Fin.wc_pt (Complex.ofReal_ne_zero.2 hv), lap_eq hv]
    have := Real.pi_pos
    push_cast
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  rw [h5 hv, h5 hv'] at h4
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h4
  have h6 : coverLap v = coverLap v' + n := by
    have h7 := congrArg Complex.im hn
    simp at h7
    have := Real.pi_pos
    nlinarith
  have h8 : n = 0 := by
    have a1 : (n:ℝ) < 1 := by rcases hσ with e | e <;> rw [e] at h1 h2 <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have a2 : (-1:ℝ) < n := by rcases hσ with e | e <;> rw [e] at h1 h2 <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have a3 : n < 1 := by exact_mod_cast a1
    have a4 : -1 < n := by exact_mod_cast a2
    omega
  rw [h8, Int.cast_zero, add_zero, lap_eq hv, lap_eq hv'] at h6
  have := Real.pi_pos
  have h9 : v⁻¹ = v'⁻¹ := by
    have := (div_left_inj' (by positivity : (2 * π) ≠ 0)).1 h6
    linarith
  exact inv_injective h9

/-- **The first far contact of the last chord is the contact of the bank next to the seed.** -/
theorem chord_foot (h : N64_4Fin.Known K s e a Z) (A : Ang a Λ) {t₀ y₀ : ℝ} (ht₀ : t₀ ∈ Icc (0:ℝ) 1) (hy₀ : y₀ ≤ -a.width)
    (hc : (slitChord a a.turns).run t₀ = realPt y₀) (hmax : ∀ y ≤ -a.width, realPt y ∈ (slitChord a a.turns).trace → y ≤ y₀) :
    ∃ v₀ : ℝ, V a Λ a.turns t₀ = realPt v₀ ∧ a.chosen.sign * v₀ < 0 ∧ realPt v₀ ∈ Z.trace ∧ a.chosen.sign * coverLap v₀ ∈ Ioo (0:ℝ) 1 ∧
      ∀ v : ℝ, a.chosen.sign * v < 0 → realPt v ∈ Z.trace → |v₀| ≤ |v| := by
  have S := h.slit
  have L := liftStep _ _ _ _ _ h
  obtain ⟨k1, k2, -, k4⟩ := yz_facts S hy₀
  have hl := (ang_facts S A k1).2.1 k2
  have h0 : (Λ (yz a y₀ : ℂ)).im ≠ 0 := fun e => by rw [e] at hl; simp at hl
  obtain ⟨n1, n2⟩ := contact' h A ht₀ k1 (by unfold en; rw [hc]; exact k4) h0
  have hneg : a.chosen.sign * (-((Λ (yz a y₀ : ℂ)).im)⁻¹) < 0 := by rw [sign_inv]; exact neg_neg_of_pos (inv_pos.2 hl)
  have hlap := (L.far _ hneg n2).1
  refine ⟨_, n1, hneg, n2, hlap, fun v hv hvZ => ?_⟩
  obtain ⟨β, hβ, hb⟩ := L.back
  obtain ⟨b1, b2, b3, b4⟩ := hb y₀ hy₀
  have hβZ := b3.1 ⟨t₀, ht₀, hc⟩
  have hsg := sign_cases a.chosen
  have nz : ∀ {v : ℝ}, a.chosen.sign * v < 0 → v ≠ 0 := fun h e => by rw [e] at h; simp at h
  have e1 : -((Λ (yz a y₀ : ℂ)).im)⁻¹ = β y₀ := by
    refine lap_inj (N62_7Fin.dual_seed S.seed).1 hsg (nz hneg) (nz b1) hlap (L.far _ b1 hβZ).1 ?_
    rw [b2, ← n1, V_proj h A le_rfl ht₀, hc]
  obtain ⟨y, hy, rfl⟩ := b4 v hv hvZ
  have h1 : y ≤ y₀ := hmax y hy ((hb y hy).2.2.1.2 hvZ)
  have h2 := hβ.monotoneOn (show y ∈ Iic _ from hy) (show y₀ ∈ Iic _ from hy₀) h1
  rw [e1]
  have a1 : ∀ v : ℝ, a.chosen.sign * v < 0 → |v| = -(a.chosen.sign * v) := fun v hv => by
    rcases hsg with e | e <;> rw [e] at hv ⊢
    · rw [abs_of_neg (by linarith)]; ring
    · rw [abs_of_pos (by linarith)]; ring
  rw [a1 _ b1, a1 _ hv]; linarith

/-- **The new part comes along the last chord into the joint.** -/
theorem chord_comes {d : Fusion} (h : glue d) (hR : Rooted d) (hk : N64_4Fin.Known d.K (Fusion.side d) (Fusion.side d) a (intrinsic d (Fusion.side d)))
    (ez : -(a.z)⁻¹ = Complex.I) (hc : a.chosen = (Fusion.side d).opp) (hs : (slitChord a a.turns).Simple) {s₀ t₀ y₀ : ℝ} (hs₀ : 0 < s₀) (hst : s₀ < t₀)
    (ht₀ : t₀ ≤ 1) (hin : ∀ t ∈ Ico s₀ t₀, (slitChord a a.turns).run t ∈ half) (hy₀ : y₀ ≤ -a.width)
    (hcy : (slitChord a a.turns).run t₀ = realPt y₀) (hmax : ∀ y ≤ -a.width, realPt y ∈ (slitChord a a.turns).trace → y ≤ y₀) :
    coverOut Complex.I ((Fusion.side d).toRight (foot d)) = a.place a.chosen (realPt y₀) ∧
    ∃ p ∈ Ico (0:ℝ) 1, ∃ ν : ℝ → ℝ, ContinuousOn ν (Icc p 1) ∧ StrictMonoOn ν (Icc p 1) ∧ ν 1 = t₀ ∧ MapsTo ν (Icc p 1) (Icc s₀ t₀) ∧
      ∀ t ∈ Icc p 1, coverOut d.u ((newPart d .right).run t) = N64_3Fin.outChart d (a.place a.chosen ((slitChord a a.turns).run (ν t))) := by
  obtain ⟨T, hT⟩ := hk.lift
  obtain ⟨Λ, c1, c2, c3, c4, c5, c6⟩ := N64_4Fin.exists_angle hk.slit hT
  have A : Ang a Λ := ⟨c1, c2, c3, c4, c5, c6⟩
  set s := Fusion.side d with hsd
  set Z := intrinsic d s with hZ
  have mt : t₀ ∈ Icc (0:ℝ) 1 := ⟨(hs₀.trans hst).le, ht₀⟩
  obtain ⟨t₁, ht₁, p, hp, κ, k1, k2, k3, k4, k5⟩ := chord_time hk A hs hs₀ hst ht₀ hin
  obtain ⟨v₀, e1, e2, e3, hl, e5⟩ := chord_foot hk A mt hy₀ hcy hmax
  have hσ : ∀ v : ℝ, a.chosen.sign * v = -(s.sign * v) := fun v => by
    rw [hc, show s.opp.sign = -s.sign from (show ∀ s : Side, s.opp.sign = -s.sign from fun s => by cases s <;> simp [Side.opp, Side.sign]) s]; ring
  have hZt : Z.run t₁ = realPt v₀ := by rw [(k5 t₁ ⟨hp.2.le, le_rfl⟩).2, k4, e1]
  have hprj : ∀ t ∈ Icc p t₁, coverOut Complex.I (Z.run t) = a.place a.chosen ((slitChord a a.turns).run (κ t)) := fun t ht => by
    obtain ⟨h1, h2⟩ := k5 t ht
    rw [← ez, h2, V_proj hk A le_rfl ⟨hs₀.le.trans h1.1, h1.2.trans ht₀⟩]
  rw [hσ] at e2
  have hf := N64_4Fin.foot_eq hk.arm (s := s) (by linarith) e3 (by rw [hσ] at hl; exact ⟨by linarith [hl.2], by linarith [hl.1]⟩)
    fun v hv hvZ => e5 v (by rw [hσ]; linarith) hvZ
  have ear : rootedArm d .right = Z.map s.toRight := by
    show (intrinsic d ((Fusion.side d).orient .right)).map _ = _
    rw [orient_right]
  have hrun : ∀ t, (rootedArm d .right).run t = s.toRight (Z.run t) := fun t => by rw [ear]; exact N64_4Fin.run_toRight s Z t
  have ef : s.toRight (foot d) = realPt v₀ := by
    rw [← hf]
    show s.toRight ((rootedArm d .right).run ((rootedArm d .right).firstTime _)) = _
    rw [ear]; rfl
  obtain ⟨r1, -, -, r4⟩ := root_arm hR .right
  have hb := before_mem h .right
  have hq : matchTime d = t₁ := by
    refine r1 ⟨hb.1.le, hb.2⟩ ⟨ht₁.1.le, ht₁.2⟩ ?_
    rw [hrun t₁, hZt, ← ef, N1_1.toRight_invol]; rfl
  refine ⟨by rw [ef, ← hZt, hprj t₁ ⟨hp.2.le, le_rfl⟩, k4, hcy], ?_⟩
  obtain ⟨χ, h3, -⟩ := new_trk h hR .right
  have hb' : beforeFoot d .right = t₁ := hq
  rw [hb'] at h3
  obtain ⟨ι, i1, i2, i3, i4, i5⟩ := inv_clock ht₁.1.le h3.cont h3.mono
  have mp : p ∈ Icc 0 t₁ := ⟨hp.1, hp.2.le⟩
  have hp' : χ p ∈ Ico (0:ℝ) 1 := by
    rw [← h3.left, ← h3.right]
    exact ⟨h3.mono.monotoneOn ⟨le_rfl, ht₁.1.le⟩ mp hp.1, h3.mono mp ⟨ht₁.1.le, le_rfl⟩ hp.2⟩
  rw [h3.left, h3.right] at i1 i2 i5
  rw [h3.right] at i4
  have hsub : Icc (χ p) 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_left hp'.1
  have e0 : ι (χ p) = p := h3.mono.injOn (i5 _ ⟨hp'.1, hp'.2.le⟩).1 mp (i5 _ ⟨hp'.1, hp'.2.le⟩).2
  have km : MapsTo ι (Icc (χ p) 1) (Icc p t₁) := fun t ht =>
    ⟨e0 ▸ i2.monotoneOn ⟨hp'.1, hp'.2.le⟩ (hsub ht) ht.1, (i5 t (hsub ht)).1.2⟩
  refine ⟨χ p, hp', κ ∘ ι, k1.comp (i1.mono hsub) km, k2.comp (i2.mono hsub) km, by show κ (ι 1) = t₀; rw [i4, k4],
    fun t ht => (k5 _ (km ht)).1, fun t ht => ?_⟩
  have h6 := h3.run _ (i5 t (hsub ht)).1
  rw [(i5 t (hsub ht)).2] at h6
  have h7 : ι t ∈ Icc (0:ℝ) 1 := ⟨(i5 t (hsub ht)).1.1, (i5 t (hsub ht)).1.2.trans ht₁.2⟩
  rw [h6, upp_out h (r4 ⟨_, h7, rfl⟩), hrun, N1_1.toRight_invol]
  exact congrArg _ (hprj _ (km ht))

end IGBlueprint.Lib.N65_3Fin
