import IGBlueprint.Lib.N62_7FinDefs
import IGBlueprint.Lib.N62_7FinCov
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N43_3FinInnC
import IGBlueprint.Lib.N29_5FinLog
import InteractingSLE.Spec.Sec7.Aux57Square

/-!
# Node 62.7: the logarithm of an interior flow line up to its landing

`liftStep : LiftStep`. Before the landing the logarithm is the simple lift of 23.1, corrected by a function of the position; the
landing point is real, all others are in the half-plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_7Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N43_3Fin (whl whl_mid whl_zero whl_one whl_cont limit_whole limit_unique exists_clk)

/-- The inverse of a strict change of clock is a change of clock. -/
theorem Clk.inv {ψ : ℝ → ℝ} (h : Clk ψ) (hs : StrictMonoOn ψ (Icc 0 1)) :
    Clk (Function.invFunOn ψ (Icc 0 1)) ∧ ∀ s ∈ Icc (0:ℝ) 1, ψ (Function.invFunOn ψ (Icc 0 1) s) = s := by
  have h1 : ∀ s ∈ Icc (0:ℝ) 1, Function.invFunOn ψ (Icc 0 1) s ∈ Icc (0:ℝ) 1 ∧ ψ (Function.invFunOn ψ (Icc 0 1) s) = s :=
    fun s hs' => ⟨Function.invFunOn_mem (h.surj hs'), Function.invFunOn_eq (h.surj hs')⟩
  refine ⟨⟨fun a ha b hb hab => ?_, fun s hs' => (h1 s hs').1, fun u hu => ⟨ψ u, h.maps hu, hs.injOn.leftInvOn_invFunOn hu⟩⟩,
    fun s hs' => (h1 s hs').2⟩
  by_contra hn
  have h2 := hs (h1 b hb).1 (h1 a ha).1 (not_le.1 hn)
  rw [(h1 b hb).2, (h1 a ha).2] at h2
  exact absurd hab (not_le.2 h2)

/-- A simple logarithm of a function gives one of its curve. -/
theorem logLift_of {z : ℂ} {g : ℝ → Sph} (hg : ContinuousOn g (Icc 0 1)) (h0 : g 0 = pt z) {ℓ : ℝ → ℂ}
    (hc : ContinuousOn ℓ (Ioc 0 1)) (hi : InjOn ℓ (Ioc 0 1)) (he : ∀ u ∈ Ioc (0:ℝ) 1, Complex.exp (ℓ u) = bb z (g u)) :
    ∃ T, LogLift z (Curve.ofFun g) T := by
  obtain ⟨ψ, hψ⟩ := exists_clocked hg
  have hs : StrictMonoOn ψ (Icc 0 1) := hψ.strict fun a b ha hab hb => by
    by_contra hn
    push Not at hn
    rcases ha.eq_or_lt with h | h
    · have h1 := he b ⟨h ▸ hab, hb⟩
      rw [hn b ⟨hab.le, le_rfl⟩, ← h, h0, bb_seed] at h1
      exact Complex.exp_ne_zero _ h1
    · have hsub : Icc a b ⊆ Ioc 0 1 := fun s hs => ⟨h.trans_le hs.1, hs.2.trans hb⟩
      have ha' : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
      have hb' : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
      obtain ⟨n, h⟩ := InteractingSLE.Sec7.exists_int_eqOn_of_exp_eq (isPreconnected_Icc (a := a) (b := b))
        (f₁ := ℓ) (f₂ := fun _ => ℓ a) (hc.mono hsub) continuousOn_const fun s hs => by
          rw [he s (hsub hs), he a (hsub ha'), hn s hs]
      exact hab.ne' (hi (hsub hb') (hsub ha') ((h b hb').trans (h a ha').symm))
  obtain ⟨hk, hinv⟩ := hψ.toClk.inv hs
  set ι := Function.invFunOn ψ (Icc 0 1)
  have hsub : Ioc (0:ℝ) 1 ⊆ Icc 0 1 := Ioc_subset_Icc_self
  have hmap : MapsTo ι (Ioc 0 1) (Ioc 0 1) := fun s hs' => by
    refine ⟨lt_of_le_of_ne (hk.maps (hsub hs')).1 fun h => ?_, (hk.maps (hsub hs')).2⟩
    have := hinv s (hsub hs')
    rw [← h, hψ.zero] at this
    exact hs'.1.ne this
  refine ⟨fun s => ℓ (ι s), hc.comp (hk.cont.mono hsub) hmap, fun s hs' t ht h => ?_, fun s hs' => ?_⟩
  · have := hi (hmap hs') (hmap ht) h
    rw [← hinv s (hsub hs'), ← hinv t (hsub ht), this]
  · rw [he _ (hmap hs'), ← hψ.run _ (hk.maps (hsub hs')), hinv s (hsub hs')]

/-- A path in the half-plane with simple logarithms seen from `z`, up to a real landing point. -/
theorem exists_log {z : ℂ} (hz : z ∈ H) {g : ℝ → Sph} (hg : Continuous g) {X : ℝ → ℂ} {φ : ℝ → ℝ} {x : ℝ}
    (h1 : g 1 = realPt x) (hm : ∀ u ∈ Ioo (0:ℝ) 1, g u = pt (X (φ u)) ∧ X (φ u) ∈ H) (hφ : ContinuousOn φ (Ioo 0 1))
    (hφm : StrictMonoOn φ (Ioo 0 1))
    (hl : ∀ v ∈ Ioo (0:ℝ) 1, ∃ l : ℝ → ℂ, ContinuousOn l (Iic (φ v)) ∧ InjOn l (Iic (φ v)) ∧
      ∀ t ≤ φ v, Complex.exp (l t) = X t - z) :
    ∃ ℓ : ℝ → ℂ, ContinuousOn ℓ (Ioc 0 1) ∧ InjOn ℓ (Ioc 0 1) ∧ ∀ u ∈ Ioc (0:ℝ) 1, Complex.exp (ℓ u) = bb z (g u) := by
  have hcl : ∀ u ∈ Ioc (0:ℝ) 1, g u ∈ closure half := fun u hu => by
    rcases hu.2.eq_or_lt with h | h
    · rw [h, h1]; exact N59_2Fin.pt_mem_closure (by simp)
    · obtain ⟨h2, h3⟩ := hm u ⟨hu.1, h⟩
      rw [h2]; exact subset_closure ⟨_, h3, rfl⟩
  have hne : ∀ u ∈ Ioc (0:ℝ) 1, bb z (g u) ≠ 0 := fun u hu h => by
    have h2 := bb_eq_zero hz (hcl u hu) h
    rcases hu.2.eq_or_lt with h3 | h3
    · rw [h3, h1] at h2
      have h4 : ((x : ℝ) : ℂ) = z := OnePoint.coe_injective h2
      have h5 : (0:ℝ) < z.im := hz
      rw [← h4] at h5; simp at h5
    · rw [(hm u ⟨hu.1, h3⟩).1] at h2
      obtain ⟨l, -, -, h4⟩ := hl u ⟨hu.1, h3⟩
      have h5 := h4 _ le_rfl
      rw [show X (φ u) = z from OnePoint.coe_injective h2, sub_self] at h5
      exact Complex.exp_ne_zero _ h5
  have hmin : ∀ u ∈ Ioi (0:ℝ), min u 1 ∈ Ioc (0:ℝ) 1 := fun u hu => ⟨lt_min hu one_pos, min_le_right _ _⟩
  obtain ⟨ℓ, hℓ, hℓe⟩ := N29_5Fin.exists_log_convex (convex_Ioi (0:ℝ)) isOpen_Ioi ⟨1, mem_Ioi.2 one_pos⟩ (q := fun u => bb z (g (min u 1)))
    ((bb_cont hz).comp (hg.comp (continuous_id.min continuous_const)).continuousOn fun u hu => hcl _ (hmin u hu))
    fun u hu => hne _ (hmin u hu)
  have he : ∀ u ∈ Ioc (0:ℝ) 1, Complex.exp (ℓ u) = bb z (g u) := fun u hu => by
    have := hℓe u hu.1
    rwa [min_eq_left hu.2] at this
  have hsub : Ioc (0:ℝ) 1 ⊆ Ioi 0 := fun u hu => hu.1
  refine ⟨ℓ, hℓ.mono hsub, ?_, he⟩
  have key : ∀ u v : ℝ, 0 < u → u < v → v ≤ 1 → ℓ u ≠ ℓ v := by
    intro u v hu huv hv h
    have hu' : u ∈ Ioo (0:ℝ) 1 := ⟨hu, huv.trans_le hv⟩
    have h2 : bb z (g u) = bb z (g v) := by rw [← he u ⟨hu, hu'.2.le⟩, ← he v ⟨hu.trans huv, hv⟩, h]
    have h3 := bb_inj hz (hcl u ⟨hu, hu'.2.le⟩) (hcl v ⟨hu.trans huv, hv⟩) h2
    rcases hv.eq_or_lt with h4 | h4
    · rw [h4, h1, (hm u hu').1] at h3
      have h5 := (hm u hu').2
      rw [show X (φ u) = ((x:ℝ):ℂ) from OnePoint.coe_injective h3] at h5
      have h6 : (0:ℝ) < ((x:ℝ):ℂ).im := h5
      simp at h6
    · have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨hu.trans huv, h4⟩
      obtain ⟨l, l1, l2, l3⟩ := hl v hv'
      have hs1 : Ioc 0 v ⊆ Ioo (0:ℝ) 1 := fun w hw => ⟨hw.1, hw.2.trans_lt h4⟩
      have hs2 : MapsTo φ (Ioc 0 v) (Iic (φ v)) := fun w hw => hφm.monotoneOn (hs1 hw) hv' hw.2
      have hslit : ∀ w ∈ Ioc 0 v, X (φ w) - star z ∈ Complex.slitPlane := fun w hw => by
        right
        have h5 : (0:ℝ) < (X (φ w)).im := (hm w (hs1 hw)).2
        have h6 : (0:ℝ) < z.im := hz
        have h7 : (X (φ w) - star z).im = (X (φ w)).im + z.im := by simp
        rw [h7]; linarith
      have hXc : ContinuousOn (fun w => X (φ w)) (Ioc 0 v) := by
        have h5 : ContinuousOn (fun w => Complex.exp (l (φ w)) + z) (Ioc 0 v) :=
          ((Complex.continuous_exp.comp_continuousOn (l1.comp (hφ.mono hs1) hs2))).add continuousOn_const
        refine h5.congr fun w hw => ?_
        show X (φ w) = Complex.exp (l (φ w)) + z
        rw [l3 _ (hs2 hw)]; ring
      obtain ⟨n, hn⟩ := InteractingSLE.Sec7.exists_int_eqOn_of_exp_eq (isPreconnected_Ioc (a := (0:ℝ)) (b := v))
        (f₁ := ℓ) (f₂ := fun w => l (φ w) - Complex.log (X (φ w) - star z))
        (hℓ.mono fun w hw => hw.1)
        ((l1.comp (hφ.mono hs1) hs2).sub ((hXc.sub continuousOn_const).clog hslit)) fun w hw => by
          rw [he w ⟨hw.1, (hs1 hw).2.le⟩, Complex.exp_sub, l3 _ (hs2 hw), Complex.exp_log (Complex.slitPlane_ne_zero (hslit w hw)),
            (hm w (hs1 hw)).1, bb_pt]
      have e1 := hn u ⟨hu, huv.le⟩
      have e2 := hn v ⟨hu.trans huv, le_rfl⟩
      rw [(hm u hu').1, (hm v hv').1] at h3
      have h3 : X (φ u) = X (φ v) := OnePoint.coe_injective h3
      rw [h, e2] at e1
      simp only [h3] at e1
      have e3 : l (φ v) = l (φ u) := by linear_combination e1
      exact huv.ne' (hφm.injOn hv' hu' (l2 (mem_Iic.2 le_rfl) (hs2 ⟨hu, huv.le⟩) e3))
  intro u hu v hv h
  rcases lt_trichotomy u v with h2 | h2 | h2
  · exact absurd h (key u v hu.1 h2 hv.2)
  · exact h2
  · exact absurd h.symm (key v u hv.1 h2 hu.2)

/-- **An interior flow line up to its landing has a simple logarithm.** -/
theorem liftStep : LiftStep := by
  intro k θ b z hk hb hz
  filter_upwards [ae_fine_half (θ := θ) hk hb hz, landStep N31_2Fin.n31_2 k θ b z hk hb hz] with h hf ⟨q, hq, hl⟩
  intro x _ _ hx
  have hP := path_of_fine hf
  have hw := hf.walks
  have hd : ∀ t ∈ Lv k θ b z h, ∀ s ≤ t, s ∈ Lv k θ b z h := fun t ⟨n, hn⟩ s hs => ⟨n, hs.trans hn⟩
  obtain ⟨φ, E, hc⟩ := exists_clk hP.ne hP.op hd
  have hcont := whl_cont hP (trk_fine hf 0).choose.bot (lands_iff.1 hl) hd hc
  have hlim := limit_whole hc hd hcont (T := Ray.endTime (around hWin z) (halfRay k θ b z h)) (fun n => ⟨n, le_rfl⟩)
    (fun a ha => by
      obtain ⟨N, hN⟩ := hw.level ha
      exact eventually_atTop.2 ⟨N, fun n hn => hN.trans_le ((strictMono_nat_of_lt_succ hw.strict).monotone hn)⟩)
    (G := Ray.geometry hWin z (halfRay k θ b z h)) (trk_fine hf)
  have he : halfPath k θ b z h = Curve.ofRaw (N43_3Fin.whole z (Xr k θ b z h) q φ hcont) :=
    limit_unique (Classical.epsilon_spec (p := fun c : Curve => directedLimit atTop (Ray.geometry hWin z (halfRay k θ b z h)) c)
      ⟨_, hlim⟩) hlim
  have he' : halfPath k θ b z h = Curve.ofFun (whl z (Xr k θ b z h) q φ) := by
    rw [he, N17_2Chart.ofFun_eq (p := N43_3Fin.whole z (Xr k θ b z h) q φ hcont) fun u => rfl]
  have hqx : q = realPt x := by
    rw [← hx, he, N4_3Rep.finish_ofRaw]
    show _ = whl z (Xr k θ b z h) q φ 1
    rw [whl_one]
  obtain ⟨ℓ, l1, l2, l3⟩ := exists_log hz hcont (X := Xr k θ b z h) (φ := φ) (x := x) (by rw [whl_one, hqx])
    (fun u hu => ⟨whl_mid hu, hP.maps (hc.maps hu)⟩) hc.cont hc.mono fun v hv => by
      obtain ⟨n, hn⟩ := hc.maps hv
      obtain ⟨-, ⟨l, a1, a2, a3⟩, -⟩ := hf.ord n
      refine ⟨l, a1.mono (Iic_subset_Iic.2 hn), a2.mono (Iic_subset_Iic.2 hn), fun t ht => ?_⟩
      rw [a3 t (ht.trans hn)]
      show _ = (N25_6Fin.posAt _ _ _ + z) - z
      rw [(hw.read (ht.trans hn)).2, add_sub_cancel_right]
  rw [he']
  exact logLift_of hcont.continuousOn whl_zero l1 l2 l3

end IGBlueprint.Lib.N62_7Fin
