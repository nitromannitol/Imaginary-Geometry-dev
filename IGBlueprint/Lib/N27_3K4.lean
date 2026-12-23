import IGBlueprint.Lib.N27_3K4Set
import IGBlueprint.Lib.N27_3FinCode
import IGBlueprint.Lib.N27_3FinComp
import IGBlueprint.Lib.N27_5FinLead
import IGBlueprint.Lib.N28_2FinRay

/-!
# Node 27.3, piece K4: equal codes give a lead

`mem_of_cod`: if two paths have the same code in `D`, one stays in `D` and the other leaves it, then the
first one runs in the image of the second one before its exit. `lead_of_code`: a ray whose code after `s₀`
is the code of a gate line, read in a gate chart anchored at the tip of its past, follows the gate line
through the chart; the offsets differ by the number of turns between the argument of the chart and the
mean of the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3K4

open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N27_5Fin (Cut Lead GoodLine regions)
open IGBlueprint.Lib.N28_2Fin (IsPath Fine)
open IGBlueprint.Lib.N24_3Fin (capOf mapOf capOf_trace mapOf_trace)
open IGBlueprint.Lib.N27_1Fin (Lg LogArc)
open IGBlueprint.Lib.N25_6Fin (Alive)

/-- **Equal codes: the image.** -/
theorem mem_of_cod {p w : ℝ → ℂ} {s₀ s₁ S : ℝ} {D : Set ℂ} (hw : ContinuousOn w (Icc 0 S)) (hS : 0 ≤ S)
    (hwS : w S ∉ D) (hp : p '' Icc s₀ s₁ ⊆ D) (hc : cod p s₀ D = cod w 0 D) :
    ∀ r ∈ Icc s₀ s₁, p r ∈ w '' Icc 0 S := by
  intro r hr
  have hcl : IsClosed (w '' Icc 0 S) := (isCompact_Icc.image_of_continuousOn hw).isClosed
  by_contra hn
  obtain ⟨c, hc1, hc2⟩ := exists_rb hcl.isOpen_compl hn
  have h1 : cod p s₀ D c := ⟨r, hr.1, hc1, fun s hs => hp ⟨s, ⟨hs.1, hs.2.trans hr.2⟩, rfl⟩⟩
  rw [hc] at h1
  obtain ⟨u, hu0, hu, huD⟩ := h1
  have huS : u ≤ S := by
    by_contra h
    exact hwS (huD S ⟨hS, (not_le.1 h).le⟩)
  exact hc2 (subset_closure hu) ⟨u, ⟨hu0, huS⟩, rfl⟩

/-- The gate line in the chart, from the tip. -/
def run (C : GateChart) (v : Passage) (y : ℂ) (u : ℝ) : ℂ := if u ≤ 0 then y else C.map (v.pos u)

theorem run_zero {C : GateChart} {v : Passage} {y : ℂ} : run C v y 0 = y := by simp [run]

theorem run_pos {C : GateChart} {v : Passage} {y : ℂ} {u : ℝ} (hu : 0 < u) :
    run C v y u = C.map (v.pos u) := by simp [run, not_le.2 hu]

theorem run_cont {C : GateChart} {v : Passage} {y : ℂ} {x S : ℝ} (dC : DifferentiableOn ℂ C.map H)
    (hy : Tendsto C.map (𝓝[H] (x : ℂ)) (𝓝 y)) (hvc : ContinuousOn v.pos (Icc 0 S)) (hv0 : v.pos 0 = x)
    (hvH : MapsTo v.pos (Ioc 0 S) H) : ContinuousOn (run C v y) (Icc 0 S) := by
  intro u hu
  rcases hu.1.eq_or_lt with rfl | h0
  · have h1 : Tendsto v.pos (𝓝[Ioc 0 S] 0) (𝓝[H] (x : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono hvH⟩
      have := (hvc 0 hu).tendsto
      rw [hv0] at this
      exact this.mono_left (nhdsWithin_mono _ Ioc_subset_Icc_self)
    have h2 : ContinuousWithinAt (run C v y) (Ioc 0 S) 0 := by
      show Tendsto _ _ _
      rw [run_zero]
      exact (hy.comp h1).congr' (eventually_mem_nhdsWithin.mono fun t ht => (run_pos ht.1).symm)
    have h3 : Icc 0 S = insert 0 (Ioc 0 S) := (Ioc_insert_left hu.2).symm
    rw [h3]
    exact continuousWithinAt_insert_self.2 h2
  · have h1 : ContinuousWithinAt (fun t => C.map (v.pos t)) (Icc 0 S) u :=
      ((dC.continuousOn.continuousAt (isOpen_H.mem_nhds (hvH ⟨h0, hu.2⟩))).comp_continuousWithinAt (hvc u hu))
    refine h1.congr_of_eventuallyEq ?_ (run_pos h0)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h0)] with t ht using run_pos ht

theorem run_inj {C : GateChart} {v : Passage} {y : ℂ} {S : ℝ} {K : Set ℂ} (iC : InjOn C.map H)
    (hoff : MapsTo C.map H Kᶜ) (hy : y ∈ K) (hvi : InjOn v.pos (Icc 0 S))
    (hvH : MapsTo v.pos (Ioc 0 S) H) : InjOn (run C v y) (Icc 0 S) := by
  have key : ∀ t ∈ Icc 0 S, 0 < t → run C v y t ≠ y := fun t ht h0 h => by
    rw [run_pos h0] at h
    exact hoff (hvH ⟨h0, ht.2⟩) (h ▸ hy)
  intro t ht u hu h
  rcases ht.1.eq_or_lt with rfl | h1 <;> rcases hu.1.eq_or_lt with rfl | h2
  · rfl
  · rw [run_zero] at h; exact absurd h.symm (key u hu h2)
  · rw [run_zero] at h; exact absurd h (key t ht h1)
  · rw [run_pos h1, run_pos h2] at h
    exact hvi ht hu (iC (hvH ⟨h1, ht.2⟩) (hvH ⟨h2, hu.2⟩) h)

/-- **Equal codes give a lead.** -/
theorem lead_of_code {k : ℝ} (hk : flowing k) {U : Window} {z : ℂ} {γ : Ray} {θ : ℝ} {n : ℕ} {s₀ : ℝ}
    (hF : Fine (around U z) γ) (hs : s₀ < Ray.endTime (around U z) γ n) (hX : (γ n).X s₀ ∈ Ioo 0 (2 * π))
    {C : GateChart} (dC : DifferentiableOn ℂ C.map H) (iC : InjOn C.map H)
    (hoff : MapsTo C.map H (hul z (s₀, (γ n).absolute s₀))ᶜ) {x : ℝ}
    (hA : Anchored C.map z (s₀, (γ n).absolute s₀) x) (hcap : points C.cap ⊆ H)
    (hL : Lift H C.map C.arg) (hT : PairLift H C.map C.turn)
    (hd : ∀ u ∈ H, Tendsto (C.turn u) (𝓝[≠] u) (𝓝 (C.arg u))) :
    ∃ m : ℤ,
      (∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t - x| < ε → Tendsto (fun u => ownMean k θ z (s₀, (γ n).absolute s₀) (C.map u) -
        chi k * C.arg u - heights k (-θ * chi k + m * period k) x u) (𝓝[H] (t : ℂ)) (𝓝 0)) ∧
      ∀ (v : Passage) (S : ℝ) (D : Set ℂ) (s₁ : ℝ), let a := Passage.ray U z γ k θ
        GoodLine v x → v.offset = -θ * chi k + m * period k → v.gateArc S → IsOpen D → C.map (v.pos S) ∉ D →
        s₀ < s₁ → s₁ ≤ Ray.endTime (around U z) γ n → InjOn a.pos (Icc s₀ s₁) → a.pos '' Icc s₀ s₁ ⊆ D →
        D \ hul z (s₀, (γ n).absolute s₀) ⊆ C.map '' points C.cap →
        cod a.pos s₀ D = cod (fun u => if u ≤ 0 then tipOf z (s₀, (γ n).absolute s₀) else C.map (v.pos u)) 0 D →
        ∃ τ, Lead k C a v τ s₀ s₁ m := by
  have hg := hF.walks.geo n
  obtain ⟨G, k₀, δ, ℓ₁, ℓ₂, ℓ₃, m, St⟩ := exists_setup hg hs.le dC iC hoff hA hL
  refine ⟨m, St.heights hg hs.le hX hk θ, ?_⟩
  intro v S D s₁ a hv hvo hvS _ hSD h01 h1n hai haD hcov hcod
  obtain ⟨⟨Γ, ζ, ρ, hR⟩, hv0, -⟩ := hv
  -- the log path of the ray
  set V : ℝ → ℂ := deck 0 ∘ Ray.logPath (around U z) γ with hV
  have hVa : LogArc (Alive (around U z) γ) V := hF.logArc 0
  have hal : ∀ t ≤ Ray.endTime (around U z) γ n, t ∈ Alive (around U z) γ := fun t ht => ⟨n, ht⟩
  have hexp : ∀ t ≤ Ray.endTime (around U z) γ n, Complex.exp (V t) = (γ n).η t := fun t ht => by
    show Complex.exp (deck 0 (Ray.logPath (around U z) γ t)) = _
    rw [N29_1.exp_deck, hF.walks.exp_logPath (hal t ht) (hF.ne_zero (hal t ht)), (hF.walks.read ht).2]
  have hpos : ∀ t, a.pos t = Complex.exp (V t) + z := fun t => rfl
  have htip : tipOf z (s₀, (γ n).absolute s₀) = Complex.exp (V s₀) + z := by
    rw [hexp _ hs.le]
    show (γ n).η (min s₀ s₀) + z = _
    rw [min_self]
  have hpast : ∀ u ≤ s₀, Complex.exp (V u) ∈ (γ n).trace s₀ := fun u hu => by
    rw [hexp u (hu.trans hs.le)]
    exact mem_insert_of_mem _ ⟨u, hu, rfl⟩
  have htl : Tendsto (Lg (capOf ((γ n).trace s₀)) (mapOf ((γ n).trace s₀))) (𝓝[H] ((-(γ n).U s₀ : ℝ) : ℂ))
      (𝓝 (V s₀)) := by
    rw [capOf_trace hg hs.le, mapOf_trace hg hs.le]
    have h1 : V s₀ = (γ n).tipLog s₀ := by
      show deck 0 (Ray.logPath (around U z) γ s₀) = _
      rw [(hF.walks.read hs.le).1]; simp [deck]
    rw [h1]
    refine N27_1Fin.tipLg_lim (hg.2.2.2 s₀ hs.le).2.1 ?_
    rw [← hexp _ hs.le]; exact Complex.exp_ne_zero _
  have hval := St.value htl
  -- the gate line in the chart
  obtain ⟨hS0, hS1, hvi, hvH⟩ := hvS
  have hvc : ContinuousOn v.pos (Icc 0 S) := hR.posCont.mono fun t ht => ⟨ht.1, ht.2.trans_lt hS1⟩
  set y := Complex.exp (V s₀) + z with hy
  have hyK : y ∈ hul z (s₀, (γ n).absolute s₀) := mem_hul.2 (by rw [hy, add_sub_cancel_right]; exact hpast _ le_rfl)
  have hwc := run_cont (v := v) (S := S) dC hval hvc hv0 hvH
  have hwi := run_inj (S := S) iC hoff hyK hvi hvH
  have hcod' : cod a.pos s₀ D = cod (run C v y) 0 D := by rw [hcod, htip]; rfl
  have hac : ContinuousOn a.pos (Icc s₀ s₁) :=
    (Complex.continuous_exp.comp_continuousOn (hVa.cont.mono fun t ht => hal t (ht.2.trans h1n))).add
      continuousOn_const
  obtain ⟨S', hS', τ, hτc, hτm, hτ0, hτ1, hτp⟩ := follow_of_image h01 hac hai hwc hwi
    (by rw [run_zero]; exact hpos s₀) (mem_of_cod hwc hS0.le (by rw [run_pos hS0]; exact hSD) haD hcod')
  have hτI : ∀ r ∈ Icc s₀ s₁, τ r ∈ Icc 0 S := fun r hr => by
    rw [← hτ0]
    exact ⟨hτm.monotoneOn ⟨le_rfl, h01.le⟩ hr hr.1,
      (hτm.monotoneOn hr ⟨h01.le, le_rfl⟩ hr.2).trans (hτ1 ▸ hS'.2)⟩
  have hτ0' : ∀ r ∈ Ioc s₀ s₁, 0 < τ r := fun r hr => by
    rw [← hτ0]; exact hτm ⟨le_rfl, h01.le⟩ (Ioc_subset_Icc_self hr) hr.1
  have hτH : ∀ r ∈ Ioc s₀ s₁, v.pos (τ r) ∈ H := fun r hr =>
    hvH ⟨hτ0' r hr, (hτI r (Ioc_subset_Icc_self hr)).2⟩
  have hτC : ∀ r ∈ Ioc s₀ s₁, C.map (v.pos (τ r)) = a.pos r := fun r hr => by
    rw [← run_pos (y := y) (hτ0' r hr)]; exact hτp r (Ioc_subset_Icc_self hr)
  have hτ1' : ∀ r ∈ Icc s₀ s₁, τ r ∈ Ico (0 : ℝ) 1 := fun r hr => ⟨(hτI r hr).1, (hτI r hr).2.trans_lt hS1⟩
  -- the arc in the tip chart
  have hArc : Arc ((γ n).trace s₀) (op (-(γ n).U s₀)) G (Alive (around U z) γ) V (fun r => v.pos (τ r) - x)
      s₀ s₁ := by
    refine ⟨hVa, h01, hal _ h1n, hpast, htl, (hvc.comp hτc hτI).sub continuousOn_const, ?_, ?_, ?_, ?_⟩
    · intro r hr w hw h
      exact hτm.injOn hr hw (hvi (hτI r hr) (hτI w hw) (sub_left_injective h))
    · show v.pos (τ s₀) - x = 0
      rw [hτ0, hv0, sub_self]
    · exact fun r hr => (sub_mem x).2 (hτH r hr)
    · intro r hr
      have h1 := St.eq _ ((sub_mem x).2 (hτH r hr))
      show _ = N27_1Fin.phys _ _ (G (v.pos (τ r) - x))
      rw [h1, sub_add_cancel, hτC r hr, hpos, add_sub_cancel_right]
  have hsecA : liftedSecants (Icc s₀ s₁) (fun r => v.pos (τ r) - x) (fun r w => v.arg (τ r) (τ w)) := by
    have hm : ∀ p ∈ secantDomain (Icc s₀ s₁), (τ p.1, τ p.2) ∈ secantDomain (Ico (0 : ℝ) 1) := fun p hp =>
      ⟨hτ1' _ hp.1, hτ1' _ hp.2.1, hτm hp.1 hp.2.1 hp.2.2⟩
    refine ⟨hR.sec.1.comp (f := fun p : ℝ × ℝ => (τ p.1, τ p.2)) ((hτc.comp continuousOn_fst fun p hp => hp.1).prodMk
      (hτc.comp continuousOn_snd fun p hp => hp.2.1)) hm, fun p hp => ?_⟩
    have h1 := hR.sec.2 _ (hm p hp)
    show ArgOf (v.arg (τ p.1) (τ p.2)) (v.pos (τ p.2) - x - (v.pos (τ p.1) - x))
    rw [sub_sub_sub_cancel_right]; exact h1
  have hsec0 : ∀ w ∈ Ioc s₀ s₁, v.arg (τ s₀) (τ w) = (v.pos (τ w) - x).arg := fun w hw => by
    rw [hτ0, ← hv0]
    exact hR.start _ ⟨hτ0' w hw, (hτ1' w (Ioc_subset_Icc_self hw)).2⟩
  have hpair : PairLift H (fun u => N27_1Fin.phys ((γ n).trace s₀) (op (-(γ n).U s₀)) (G u))
      (fun u w => C.turn (u + x) (w + x)) := by
    refine ⟨hT.1.comp (f := fun p : ℂ × ℂ => (p.1 + x, p.2 + x)) (by fun_prop) fun p hp =>
      ⟨(add_mem x).2 hp.1, (add_mem x).2 hp.2.1, fun h => hp.2.2 (add_right_cancel h)⟩, fun u hu w hw huw => ?_⟩
    have h1 := hT.2 _ ((add_mem x).2 hu) _ ((add_mem x).2 hw) fun h => huw (add_right_cancel h)
    beta_reduce
    rw [St.eq u hu, St.eq w hw, sub_sub_sub_cancel_right]
    rw [add_sub_add_right_eq_sub] at h1
    exact h1
  have hdiag : ∀ u ∈ H, Tendsto (fun w => C.turn (u + x) (w + x)) (𝓝[≠] u) (𝓝 (C.arg (u + x))) := by
    intro u hu
    refine (hd _ ((add_mem x).2 hu)).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact ((by fun_prop : Continuous fun w : ℂ => w + x).tendsto u).mono_left nhdsWithin_le_nhds
    · exact eventually_mem_nhdsWithin.mono fun w hw h => hw (add_right_cancel h)
  have hnear := arg_near St.tip St.logs hArc hsecA hsec0 hpair hdiag St.arg
  refine ⟨τ, h01, fun r hr => hal r (hr.2.trans h1n), hτc, hτm, hτ0, ?_, ?_, hτC, ?_, ?_⟩
  · have h1 := hτI s₁ ⟨h01.le, le_rfl⟩
    exact ⟨hτ0' s₁ ⟨h01, le_rfl⟩, h1.2.trans_lt hS1, hvi.mono (Icc_subset_Icc_right h1.2),
      hvH.mono_left (Ioc_subset_Ioc_right h1.2)⟩
  · intro r hr
    obtain ⟨u, hu, hue⟩ := hcov ⟨haD ⟨r, Ioc_subset_Icc_self hr, rfl⟩, by
      rw [← hτC r hr]; exact hoff (hτH r hr)⟩
    rw [← hτC r hr] at hue
    exact iC (hcap hu) (hτH r hr) hue ▸ hu
  · intro r hr
    filter_upwards [hnear r hr] with p hp h1 h2 h12
    have h3 := hp h1 h2 h12
    beta_reduce at h3
    rw [sub_add_cancel, sub_add_cancel] at h3
    exact h3
  · rw [hvo]
    show -θ * chi k - ((0 : ℤ) : ℝ) * _ + _ = _
    simp

end IGBlueprint.Lib.N27_3K4
