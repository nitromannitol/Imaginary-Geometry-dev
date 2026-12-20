import IGBlueprint.Lib.N59_2DeckAnchor
import IGBlueprint.Lib.N59_2ReadTransition
import IGBlueprint.Lib.N59_2CoverChartLift

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex Function
open QuantumZipper.CA
namespace IGBlueprint.Lib.N59_2

/-- Before the first landing, the actual literal cover read changes
by the exact negative deck multiple of the field period. -/
theorem deck_coverRead_shift {A : Curve} {u : ℂ} (hu : u∈H)
    (ha : A.liftedStem u) (hopen : A.openTrace⊆half)
    (k : ℝ) (h : HField) (n : ℤ) (b : Side→ℝ)
    (hr : A.coverRead k u h b) :
    (A.map (coverShift n)).coverRead k u h (fun s => b s-n*period k) := by
  by_cases hn : n=0
  · subst n
    have hId : coverShift 0=id := by simpa [coverShift] using reciprocal_shift_identity
    rw [hId,N61_1.map_id_curve]
    simpa using hr
  let B := A.map (coverShift n)
  obtain ⟨hb,ho⟩ := coverShift_liftedStem hu ha hopen n
  have hx : A.freshChart A.driver := hr.1
  obtain ⟨a,b₁,c,d,hdet,he⟩ := deck_transition_exists hu ha hopen n
  obtain ⟨y,hxy,hyfresh⟩ := deck_fresh_transition hu ha hopen hx n hdet he
  have hBfresh : B.freshChart B.driver := Classical.epsilon_spec ⟨y,hyfresh⟩
  have hy : B.driver=y := hyfresh.2.2.2 _ hBfresh.2.2.1
  let x := A.driver
  let M := realMobius a b₁ c d
  let G := realMobius d (-b₁) (-c) a
  have hdet' : 0<d*a-(-b₁)*(-c) := by nlinarith
  obtain ⟨w,hwden,hxr,h₁,h₂⟩ := deck_anchor hu ha hopen hx hn hdet he
  have hxden : c*x+d≠0 := fun hh => by rw [hh,zero_div] at hxr; exact (lt_irrefl _ hxr)
  have hMx : (a*x+b₁)/(c*x+d)=y := by
    have h := mobiusSphere_pt hdet (by exact_mod_cast hxden : (c:ℂ)*x+d≠0)
    change mobiusSphere a b₁ c d (realPt x)=pt (M x) at h
    rw [hxy] at h
    apply_fun value at h
    have he : M (x:ℂ)=(((a*x+b₁)/(c*x+d):ℝ):ℂ) := by unfold M realMobius; push_cast; rfl
    change (y:ℂ)=M x at h
    rw [he] at h
    exact_mod_cast h.symm
  have hyden : -c*y+a≠0 := by
    have he : -c*y+a=(a*d-b₁*c)/(c*x+d) := by
      rw [←hMx]
      field_simp [hxden] <;> ring
    rw [he]
    exact div_ne_zero hdet.ne' hxden
  have hGy : (d*y-b₁)/(-c*y+a)=x := by
    apply (div_eq_iff hyden).2
    have hprod : a*x+b₁=y*(c*x+d) := (div_eq_iff hxden).1 hMx
    linear_combination -hprod
  let β (z : ℂ) := -2*(((c:ℂ)*z+d)/((c*w+d:ℝ):ℂ)).arg
  have hβ := (mobius_normalized_argument (a:=a) (b:=b₁) hdet hwden).1
  have hβlim := (mobius_normalized_argument (a:=a) (b:=b₁) hdet hwden).2
  have hchange := cover_chart_lift_change hu ha hopen n hdet he (β:=β) hβ (by simpa only [β,sub_eq_add_neg,neg_mul] using h₁) h₂
  have hBhydro := finite_halfCut_hydro ⟨0,hb.2.1⟩ hb.2.2.1.1
  have hAhydro := finite_halfCut_hydro ⟨0,ha.2.1⟩ ha.2.2.1.1
  have hBcover := cover_chart_lift_finite hu ⟨0,hb.2.1⟩ hb.2.2.1.1
  have hG (z : ℂ) (hz : z∈H) : G z∈H := realMobius_mem_H hdet' hz
  have hMG (z : ℂ) (hz : z∈H) : realMobius a b₁ c d (G z)=z := by
    simpa only [neg_neg,M,G] using realMobius_inv_apply hdet' hz
  have hF : EqOn (localCoord (coverOut u ∘ B.hydroChart))
      (localCoord (coverOut u ∘ A.hydroChart) ∘ G) H := by
    intro z hz
    have hEq := he (subset_closure (show pt (G z)∈half from ⟨G z,hG z hz,rfl⟩))
    change B.hydroChart (mobiusSphere a b₁ c d (pt (G z)))=coverShift n (A.hydroChart (pt (G z))) at hEq
    rw [mobiusSphere_pt hdet (realMobius_denom_ne_zero hdet (hG z hz)),hMG z hz] at hEq
    obtain ⟨v,hv,hvEq⟩ := hAhydro.1.1.2.2.1.mapsTo (show pt (G z)∈half from ⟨_,hG z hz,rfl⟩)
    change value (coverOut u (B.hydroChart (pt z)))=value (coverOut u (A.hydroChart (pt (G z))))
    rw [hEq,←hvEq,cover_deck_sphere hu hv.1]
  let e (z : ℂ) := -chi k*(fullTurn*(n:ℝ)-β (G z))
  let s₀ := -chi k*(fullTurn*(n:ℝ))
  have hGd : DifferentiableOn ℂ G H := fun z hz =>
    (N28_3.hasDerivAt_realMobius (realMobius_denom_ne_zero hdet' hz)).differentiableAt.differentiableWithinAt
  have hecont : ContinuousOn e H := continuousOn_const.mul (continuousOn_const.sub (hβ.1.comp hGd.continuousOn hG))
  have heq (z : ℂ) (hz : z∈H) :
      -chi k*(coverArgument (localCoord B.hydroChart z)+B.hydroArg z)=
      -chi k*(coverArgument (localCoord A.hydroChart (G z))+A.hydroArg (G z))+e z := by
    have h := hchange (G z) (hG z hz)
    rw [hMG z hz] at h
    dsimp only [e]
    linear_combination (-chi k)*h
  let R (r : ℝ) := (d*r-b₁)/(-c*r+a)
  have hRc : ContinuousAt R y := by
    dsimp [R]
    exact (continuousAt_const.mul continuousAt_id |>.sub continuousAt_const).div
      (continuousAt_const.mul continuousAt_id |>.add continuousAt_const) hyden
  have hR0 : R y=x := hGy
  have hcont : ContinuousAt (fun r => (c*R r+d)/(c*w+d)) y := by fun_prop
  have hrat : ∀ᶠ r in 𝓝 y,0<(c*R r+d)/(c*w+d) := hcont.eventually_mem
    (show Ioi 0∈𝓝 ((c*R y+d)/(c*w+d)) by rw [hR0]; exact Ioi_mem_nhds hxr)
  have hdenE : ∀ᶠ r in 𝓝 y,-c*r+a≠0 :=
    (continuousAt_const.mul continuousAt_id |>.add continuousAt_const).eventually_ne hyden
  obtain ⟨ε,hε,hεB⟩ := Metric.mem_nhds_iff.1 (hrat.and hdenE)
  have helim (r : ℝ) (hr : r∈Ioo (y-ε) (y+ε)) : Tendsto e (𝓝[H] (r:ℂ)) (𝓝 s₀) := by
    have hrball : r∈ball y ε := by rw [mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith [hr.1,hr.2]
    have hgood := hεB hrball
    change 0<(c*R r+d)/(c*w+d) ∧ -c*r+a≠0 at hgood
    have hGc := (N28_3.hasDerivAt_realMobius (a:=d) (b:=-b₁)
      (by exact_mod_cast hgood.2 : ((-c:ℝ):ℂ)*r+a≠0)).continuousAt
    have hrEq : G r=(R r:ℂ) := by unfold R G realMobius; push_cast; rfl
    have hGlim : Tendsto G (𝓝[H] (r:ℂ)) (𝓝[H] (R r:ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
      · rw [←hrEq]
        exact hGc.tendsto.mono_left nhdsWithin_le_nhds
      · have hmem : ∀ᶠ z in 𝓝[H] (r:ℂ),z∈H := self_mem_nhdsWithin
        exact hmem.mono fun z hz => hG z hz
    have hβ' := (hβlim _ hgood.1).comp hGlim
    have hh := (tendsto_const_nhds (x:=(-chi k))).mul
      ((tendsto_const_nhds (x:=fullTurn*(n:ℝ))).sub hβ')
    simpa only [e,s₀,Function.comp_apply,sub_zero] using hh
  have hread := readsAtTip_mobius_transfer hdet hr hBfresh (by rw [hy]; exact hyden)
    (by rw [hy]; exact hGy) hF hBcover hecont heq hε
    (by rw [hy]; exact helim)
  change B.coverRead k u h (fun s => b s+s₀) at hread
  convert hread using 2 <;> dsimp [s₀,fullTurn,period] <;> ring

end IGBlueprint.Lib.N59_2
