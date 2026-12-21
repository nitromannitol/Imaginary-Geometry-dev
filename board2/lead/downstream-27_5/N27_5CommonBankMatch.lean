import IGBlueprint.Lib.N27_5CommonLaunchMean
import IGBlueprint.Lib.N27_5UnionBankRead

/-! The retained union and individual harmonic representatives give
the same physical bank correction. Its full zero limit and compact
bound survive the actual local opening transition, and the two
calibrated common flank heights determine the reference step mean. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Classical N25Bank

namespace IGBlueprint.Lib.N27_5CommonBankMatch
open N27_5CommonLaunchMean N27_5UnionBankRead N27_5GateBound
open N27_5GateFlankTransfer N27_5GateRemoval

/-- The actual 25.5 odd remainder, on the earlier-record rational
collar, controls the union-versus-individual mean on the actual
opening even when their real coordinates differ. -/
theorem transported_union_remainder {U A B : Window} {M M₀ : Fld U} {m m₀ : ℂ→ℝ}
    (hBA : B≤A) (hBU : B≤U) (hm : Harmonic (points B) m) (hm₀ : Harmonic (points A) m₀)
    (hM : Represents M (points B) m) (hM₀ : Represents M₀ (points A) m₀)
    {f g T : ℂ→ℂ} {r s ρ : ℝ} (hρ : ρ<r)
    (hMap : MapsTo f (halfDisk r) (points B))
    (hOdd : OddAcrossHyp[r,hvalue (M-M₀)∘f])
    (hTmap : MapsTo T (halfDisk s) (halfDisk ρ)) (hEq : EqOn (f∘T) g (halfDisk s))
    (hAccess : ∀ x∈Ioo (-s) s,∃ y∈Ioo (-r) r,Tendsto T (𝓝[H] (x:ℂ)) (𝓝[H] (y:ℂ))) :
    (∃ C : ℝ,∀ z∈halfDisk s,|m (g z)-m₀ (g z)|≤C) ∧
      ∀ x∈Ioo (-s) s,Tendsto (fun z=>m (g z)-m₀ (g z)) (𝓝[H] (x:ℂ)) (𝓝 0) := by
  have hValue := hvalue_sub_eq hBA hBU hm hm₀ hM hM₀
  obtain ⟨C,hC⟩ := odd_correction_bound hρ hOdd
  constructor
  · refine ⟨C,fun z hz=>?_⟩
    have he := hEq hz
    change f (T z)=g z at he
    rw [←he,←show hvalue (M-M₀) (f (T z))=m (f (T z))-m₀ (f (T z)) from
      hValue (hMap ⟨(hTmap hz).1,ball_subset_ball hρ.le (hTmap hz).2⟩)]
    exact hC _ (hTmap hz)
  · intro x hx
    obtain ⟨y,hy,hT⟩ := hAccess x hx
    have hxB : (x:ℂ)∈ball (0:ℂ) s := by
      rw [mem_ball_zero_iff,norm_real,Real.norm_eq_abs,abs_lt]
      exact hx
    exact transport_zero_bank hxB hEq hT (union_individual_bank_limit hBA hBU
      hm hm₀ hM hM₀ hMap hOdd hy)

/-- The physical common mean, corrected by its actual derivative
lift, matches the literal reference step mean on a whole launch
interval. The own mean uses the same opening and angular mark as
the common integer-turn comparison. -/
theorem actual_launch_match {S : Window} {F f T : ℂ→ℂ} {m m₀ a b : ℂ→ℝ}
    {k θ x r ρ : ℝ} {j : ℤ} (hr : 0<r) (hρ : 0<ρ)
    (hF : DifferentiableOn ℂ F H) (hFM : MapsTo F H (points S))
    (hm : Harmonic (points S) m) (ha : Lift H F a)
    (hT : DifferentiableOn ℂ T (ball (0:ℂ) r))
    (hReal : ∀ z∈ball (0:ℂ) r,z.im=0→(T z).im=0)
    (hMap : MapsTo T (halfDisk r) H) (hInj : InjOn T (halfDisk r)) (hx : T 0=(x:ℂ))
    (hEq : EqOn (F∘T) f (halfDisk r))
    (hUnion : ∃ C : ℝ,∀ z∈halfDisk r,|m (f z)-m₀ (f z)|≤C)
    (hZero : ∀ t∈Ioo (-r) r,Tendsto (fun z=>m (f z)-m₀ (f z)) (𝓝[H] (t:ℂ)) (𝓝 0))
    (hOwnBound : ∃ C : ℝ,∀ z∈halfDisk r,|m₀ (f z)-chi k*b z|≤C)
    (hOwn : ∀ t∈Ioo (-r) r,t≠0→Tendsto (fun z=>m₀ (f z)-chi k*b z)
      (𝓝[H] (t:ℂ)) (𝓝 ((if t<0 then -lam k else lam k)-θ*chi k)))
    (hLift : ∀ z∈halfDisk r,b z-a (T z)=(deriv T z).arg+(j:ℝ)*fullTurn)
    (hLiftLim : ∀ t∈Ioo (-r) r,Tendsto (fun z=>b z-a (T z)) (𝓝[H] (t:ℂ)) (𝓝 ((j:ℝ)*fullTurn)))
    (B : Steps) (hB : B.valid)
    (hSteps : ∀ y∈Ioo (-ρ) ρ,y≠0→y+x∉B.changes ∧
      B.value (y+x)=(if y<0 then -lam k else lam k)-(θ-(j:ℝ)*fullTurn)*chi k) :
    ∃ R>0,∀ t∈Ioo (-R) R,Tendsto
      (fun z=>m (F (z+(x:ℂ)))-chi k*a (z+(x:ℂ))-B.mean (z+(x:ℂ)))
      (𝓝[H] (t:ℂ)) (𝓝 0) := by
  let g (z : ℂ) := m (F z)-chi k*a z
  have hg : Harmonic H g := harmonic_corrected_mean k hF hFM hm ha
  have hBound : ∃ C : ℝ,∀ z∈halfDisk r,|g (T z)|≤C :=
    corrected_source_bound k hEq hUnion hOwnBound hLift
  have hSource : ∀ t∈Ioo (-r) r,t≠0→Tendsto (g∘T) (𝓝[H] (t:ℂ))
      (𝓝 (if t<0 then -lam k-(θ-(j:ℝ)*fullTurn)*chi k else lam k-(θ-(j:ℝ)*fullTurn)*chi k)) := by
    intro t ht hn
    have htB : (t:ℂ)∈ball (0:ℂ) r := by
      rw [mem_ball_zero_iff,norm_real,Real.norm_eq_abs,abs_lt]
      exact ht
    have h := flank_value hr htB hn hEq (hZero t ht) (hOwn t ht hn) (hLiftLim t ht)
    split_ifs with hsign <;> simpa [g,Function.comp_def,hsign] using h
  have hSteps' : ∀ y∈Ioo (-ρ) ρ,y≠0→y+x∉B.changes ∧
      B.value (y+x)=(if y<0 then -lam k-(θ-(j:ℝ)*fullTurn)*chi k else lam k-(θ-(j:ℝ)*fullTurn)*chi k) := by
    intro y hy hn
    obtain ⟨hNot,hV⟩ := hSteps y hy hn
    exact ⟨hNot,by split_ifs with hsign <;> simpa [hsign] using hV⟩
  exact exists_launch_match hr hρ hg B hB hT hReal hMap hInj hx hSource hBound hSteps'

end IGBlueprint.Lib.N27_5CommonBankMatch

#print axioms IGBlueprint.Lib.N27_5CommonBankMatch.transported_union_remainder
#print axioms IGBlueprint.Lib.N27_5CommonBankMatch.actual_launch_match
