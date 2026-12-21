import IGBlueprint.Lib.N27_5CommonBankMatch
import IGBlueprint.Lib.N27_5GateTurnTransport
import IGBlueprint.Lib.N27_5GateData
import IGBlueprint.Lib.N4_6PositiveReal

/-! The same physical union harmonic representative and common
chart yield both calibrated gate means, with two integers determined
before reference completion and one common normalized step word. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Classical

namespace IGBlueprint.Lib.N27_5PairedMeanMatch
open N27_5CommonBankMatch N27_5GateTurnTransport N27_5GateData N4_6PositiveReal

/-- Exact physical individual-opening data for one launch of the
common chart. The odd union remainder and grounded own mean refer
to the same physical conditional field used in the survey. -/
structure LaunchRead (F : ℂ→ℂ) (m : ℂ→ℝ) (k θ x : ℝ) where
  r : ℝ
  pos : 0<r
  f : ℂ→ℂ
  T : ℂ→ℂ
  b : ℂ→ℝ
  m₀ : ℂ→ℝ
  lift : Lift (halfDisk r) f b
  T_diff : DifferentiableOn ℂ T (ball (0:ℂ) r)
  T_real : ∀ z∈ball (0:ℂ) r,z.im=0→(T z).im=0
  T_map : MapsTo T (halfDisk r) H
  T_inj : InjOn T (halfDisk r)
  T_base : T 0=(x:ℂ)
  same_chart : EqOn (F∘T) f (halfDisk r)
  union_bound : ∃ C : ℝ,∀ z∈halfDisk r,|m (f z)-m₀ (f z)|≤C
  union_zero : ∀ t∈Ioo (-r) r,Tendsto (fun z=>m (f z)-m₀ (f z)) (𝓝[H] (t:ℂ)) (𝓝 0)
  own_bound : ∃ C : ℝ,∀ z∈halfDisk r,|m₀ (f z)-chi k*b z|≤C
  own_flank : ∀ t∈Ioo (-r) r,t≠0→Tendsto (fun z=>m₀ (f z)-chi k*b z)
    (𝓝[H] (t:ℂ)) (𝓝 ((if t<0 then -lam k else lam k)-θ*chi k))

/-- The actual integer of one protected launch is independent of
the other step height. For that integer, the mean matches any
reference word with the same two local flank heights. -/
theorem calibrated_match_full {S : Window} {F : ℂ→ℂ} {m a : ℂ→ℝ} {k θ x : ℝ}
    (hF : DifferentiableOn ℂ F H) (hFM : MapsTo F H (points S))
    (hm : Harmonic (points S) m) (ha : Lift H F a) (d : LaunchRead F m k θ x) :
    ∃ (δ : ℝ) (j : ℤ),0<δ ∧ δ<d.r ∧
      (∀ z∈halfDisk δ,d.b z-a (d.T z)=(deriv d.T z).arg+(j:ℝ)*fullTurn) ∧
      (∀ (B : Steps) (ρ : ℝ),B.valid→0<ρ→
      (∀ y∈Ioo (-ρ) ρ,y≠0→y+x∉B.changes ∧
        B.value (y+x)=(if y<0 then -lam k else lam k)-(θ-(j:ℝ)*fullTurn)*chi k)→
      ∃ R>0,∀ t∈Ioo (-R) R,Tendsto
        (fun z=>m (F (z+(x:ℂ)))-chi k*a (z+(x:ℂ))-B.mean (z+(x:ℂ)))
        (𝓝[H] (t:ℂ)) (𝓝 0)) := by
  obtain ⟨D,hD,hDeriv⟩ := reflected_deriv_positive (x:=0) (by simpa using d.pos)
    (by simpa using d.T_diff) (by simpa using d.T_real)
    (fun _ hz=>d.T_map ⟨hz.2,hz.1⟩) (d.T_inj.mono fun _ hz=>⟨hz.2,hz.1⟩)
  have hPos : 0<(deriv d.T 0).re := by simpa [hDeriv] using hD
  obtain ⟨δ,hδ,hδr,j,hLift,hLiftLim⟩ := protected_turn_transport d.pos hF ha d.lift
    d.T_diff d.same_chart d.T_map d.T_real hPos
  have hSub : halfDisk δ⊆halfDisk d.r := fun z hz=>⟨hz.1,ball_subset_ball hδr.le hz.2⟩
  have hI : Ioo (-δ) δ⊆Ioo (-d.r) d.r := fun t ht=>⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨C,hC⟩ := d.union_bound
  obtain ⟨C₀,hC₀⟩ := d.own_bound
  refine ⟨δ,j,hδ,hδr,hLift,fun B ρ hB hρ hSteps=>?_⟩
  exact actual_launch_match hδ hρ hF hFM hm ha
    (d.T_diff.mono (ball_subset_ball hδr.le)) (fun z hz=>d.T_real z (ball_subset_ball hδr.le hz))
    (d.T_map.mono_left hSub) (d.T_inj.mono hSub) d.T_base (d.same_chart.mono hSub)
    ⟨C,fun z hz=>hC z (hSub hz)⟩ (fun t ht=>d.union_zero t (hI ht))
    ⟨C₀,fun z hz=>hC₀ z (hSub hz)⟩ (fun t ht hn=>d.own_flank t (hI ht) hn)
    hLift (fun t ht=>hLiftLim t (by rw [mem_ball_zero_iff,norm_real,Real.norm_eq_abs,abs_lt];exact ht))
    B hB hSteps

/-- Mean-only consequence of the full calibrated read. -/
theorem calibrated_match {S : Window} {F : ℂ→ℂ} {m a : ℂ→ℝ} {k θ x : ℝ}
    (hF : DifferentiableOn ℂ F H) (hFM : MapsTo F H (points S))
    (hm : Harmonic (points S) m) (ha : Lift H F a) (d : LaunchRead F m k θ x) :
    ∃ j : ℤ,∀ (B : Steps) (ρ : ℝ),B.valid→0<ρ→
      (∀ y∈Ioo (-ρ) ρ,y≠0→y+x∉B.changes ∧
        B.value (y+x)=(if y<0 then -lam k else lam k)-(θ-(j:ℝ)*fullTurn)*chi k)→
      ∃ R>0,∀ t∈Ioo (-R) R,Tendsto
        (fun z=>m (F (z+(x:ℂ)))-chi k*a (z+(x:ℂ))-B.mean (z+(x:ℂ)))
        (𝓝[H] (t:ℂ)) (𝓝 0) := by
  obtain ⟨δ,j,hδ,hδr,hLift,hMatch⟩ := calibrated_match_full hF hFM hm ha d
  exact ⟨j,hMatch⟩

/-- Both actual ordinary launch reads determine one common gate
word, whose two real collar means match the same corrected union
field. The integer data are exactly from the two individual lifts. -/
theorem paired_match_full {S : Window} {F : ℂ→ℂ} {m a : ℂ→ℝ} {k θ φ : ℝ}
    (hF : DifferentiableOn ℂ F H) (hFM : MapsTo F H (points S))
    (hm : Harmonic (points S) m) (ha : Lift H F a)
    (left : LaunchRead F m k θ 0) (right : LaunchRead F m k φ 1) :
    ∃ (i j : ℤ) (δ₀ δ₁ R₀ R₁ : ℝ),0<δ₀ ∧ δ₀<left.r ∧ 0<δ₁ ∧ δ₁<right.r ∧
      (∀ z∈halfDisk δ₀,left.b z-a (left.T z)=(deriv left.T z).arg+(i:ℝ)*fullTurn) ∧
      (∀ z∈halfDisk δ₁,right.b z-a (right.T z)=(deriv right.T z).arg+(j:ℝ)*fullTurn) ∧
      0<R₀ ∧ 0<R₁ ∧
      let B := gateSteps k (θ-(i:ℝ)*fullTurn) (φ-(j:ℝ)*fullTurn)
      (∀ t∈Ioo (-R₀) R₀,Tendsto (fun z=>m (F z)-chi k*a z-B.mean z) (𝓝[H] (t:ℂ)) (𝓝 0)) ∧
      ∀ t∈Ioo (-R₁) R₁,Tendsto (fun z=>m (F (z+1))-chi k*a (z+1)-B.mean (z+1))
        (𝓝[H] (t:ℂ)) (𝓝 0) := by
  obtain ⟨δ₀,i,hδ₀,hδ₀r,hLift₀,hi⟩ := calibrated_match_full hF hFM hm ha left
  obtain ⟨δ₁,j,hδ₁,hδ₁r,hLift₁,hj⟩ := calibrated_match_full hF hFM hm ha right
  let α := θ-(i:ℝ)*fullTurn
  let β := φ-(j:ℝ)*fullTurn
  let B := gateSteps k α β
  have hB : B.valid := gateSteps_valid k α β
  have hZero : ∀ y∈Ioo (-(1/4:ℝ)) (1/4),y≠0→y+0∉B.changes ∧
      B.value (y+0)=(if y<0 then -lam k else lam k)-α*chi k := by
    intro y hy hn
    refine ⟨?_,by simpa using freeAt_zero_steps k α β y hy hn⟩
    have hHalf : y≠(1/2:ℝ) := by intro he;linarith [hy.2]
    have hOne : y≠(1:ℝ) := by intro he;linarith [hy.2]
    simp [B,gateSteps,hn,hHalf,hOne]
  have hOne : ∀ y∈Ioo (-(1/4:ℝ)) (1/4),y≠0→y+1∉B.changes ∧
      B.value (y+1)=(if y<0 then -lam k else lam k)-β*chi k := by
    intro y hy hn
    refine ⟨?_,by simpa [add_comm] using freeAt_one_steps k α β y hy hn⟩
    have hZero' : y+1≠(0:ℝ) := by intro he;linarith [hy.1]
    have hHalf : y+1≠(1/2:ℝ) := by intro he;linarith [hy.1]
    have hOne' : y+1≠(1:ℝ) := by intro he;apply hn;linarith
    simp [B,gateSteps,hZero',hHalf,hOne']
  obtain ⟨R₀,hR₀,hM₀⟩ := hi B (1/4) hB (by norm_num) hZero
  obtain ⟨R₁,hR₁,hM₁⟩ := hj B (1/4) hB (by norm_num) hOne
  refine ⟨i,j,δ₀,δ₁,R₀,R₁,hδ₀,hδ₀r,hδ₁,hδ₁r,hLift₀,hLift₁,hR₀,hR₁,?_,?_⟩
  · simpa [B,α,β] using hM₀
  · simpa [B,α,β] using hM₁

/-- Mean-only paired statement with its original signature. -/
theorem paired_match {S : Window} {F : ℂ→ℂ} {m a : ℂ→ℝ} {k θ φ : ℝ}
    (hF : DifferentiableOn ℂ F H) (hFM : MapsTo F H (points S))
    (hm : Harmonic (points S) m) (ha : Lift H F a)
    (left : LaunchRead F m k θ 0) (right : LaunchRead F m k φ 1) :
    ∃ (i j : ℤ) (R₀ R₁ : ℝ),0<R₀ ∧ 0<R₁ ∧
      let B := gateSteps k (θ-(i:ℝ)*fullTurn) (φ-(j:ℝ)*fullTurn)
      (∀ t∈Ioo (-R₀) R₀,Tendsto (fun z=>m (F z)-chi k*a z-B.mean z) (𝓝[H] (t:ℂ)) (𝓝 0)) ∧
      ∀ t∈Ioo (-R₁) R₁,Tendsto (fun z=>m (F (z+1))-chi k*a (z+1)-B.mean (z+1))
        (𝓝[H] (t:ℂ)) (𝓝 0) := by
  obtain ⟨i,j,δ₀,δ₁,R₀,R₁,hδ₀,hδ₀r,hδ₁,hδ₁r,hLift₀,hLift₁,hR₀,hR₁,hM₀,hM₁⟩ :=
    paired_match_full hF hFM hm ha left right
  exact ⟨i,j,R₀,R₁,hR₀,hR₁,hM₀,hM₁⟩

end IGBlueprint.Lib.N27_5PairedMeanMatch

#print axioms IGBlueprint.Lib.N27_5PairedMeanMatch.calibrated_match
#print axioms IGBlueprint.Lib.N27_5PairedMeanMatch.paired_match

#print axioms IGBlueprint.Lib.N27_5PairedMeanMatch.calibrated_match_full
#print axioms IGBlueprint.Lib.N27_5PairedMeanMatch.paired_match_full
