import IGBlueprint.Lib.N27_5ExpTurnLocal
import IGBlueprint.Lib.N27_5LogExterior
import IGBlueprint.Lib.N5_3LiftTransport
import IGBlueprint.Lib.N21_2

/-! The actual physical opening is the composition of the disk
logarithm, the log-plane inverse, and the physical exponential. One
real divided-difference argument is obtained by adding their arguments
and the specified whole turn, including on the diagonal. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N27_5OpeningComposition
open N27_5LogExterior N27_5ExpTurnLocal N27_5GateLift N4_2

/-- A whole deck turn preserves the actual argument predicate. -/
theorem argOf_add_deck {a : ℝ} {z : ℂ} (h : ArgOf a z) (j : ℤ) : ArgOf (a+(j:ℝ)*fullTurn) z := by
  have hturn : cis ((j:ℝ)*fullTurn)=1 := by
    unfold fullTurn
    rw [mul_comm]
    exact N21_2.cis_int j
  refine ⟨h.1,?_⟩
  rw [N21_2.cis_add,hturn,mul_one]
  exact h.2

/-- Translation leaves the divided difference, including its diagonal,
unchanged. -/
theorem dd_translate (g : ℂ→ℂ) (c u v : ℂ) :
    dd (fun z=>g z+c) u v=dd g u v := by
  by_cases h : u=v
  · subst v
    simp [dd,deriv_add_const]
  · simp only [dd,if_neg h]
    congr 1
    ring

/-- A full normalized lift (continuous also on the diagonal) of a
chart yields its genuine local GateChart data on an open cap. -/
theorem good_of_full_lift {cap O : Window} {F : ℂ→ℂ} {B : ℂ→ℂ→ℝ}
    (hcap : points cap⊆H) (hConn : IsConnected (points cap))
    (hf : DifferentiableOn ℂ F (points cap)) (hMap : MapsTo F (points cap) (points O))
    (hBc : ContinuousOn (Function.uncurry B) (points cap×ˢ points cap))
    (hB : ∀ u∈points cap,∀ v∈points cap,ArgOf (B u v) (dd F u v))
    (hSym : ∀ u∈points cap,∀ v∈points cap,B u v=B v u) :
    (⟨cap,F,B,fun z=>B z z⟩ : GateChart).good O := by
  have hi : InjOn F (points cap) := by
    intro u hu v hv he
    by_contra hn
    have hz := (hB u hu v hv).1
    rw [dd,if_neg hn,he,sub_self,zero_div] at hz
    exact hz rfl
  refine ⟨hcap,hConn,hf,hi,hMap,⟨hBc.comp (continuous_id.prodMk continuous_id).continuousOn (fun z hz=>⟨hz,hz⟩),?_⟩,⟨hBc.mono (fun p hp=>⟨hp.1,hp.2.1⟩),?_⟩,?_⟩
  · intro z hz
    simpa [dd] using hB z hz z hz
  · intro u hu v hv hn
    refine ⟨?_,hSym u hu v hv⟩
    have h := hB u hu v hv
    rw [dd,if_neg hn] at h
    have he : (F u-F v)/(u-v)=(F v-F u)/(v-u) := by
      field_simp [sub_ne_zero.2 hn,sub_ne_zero.2 hn.symm] <;> ring
    rwa [he] at h
  · intro z hz
    have hc := hBc.comp (continuous_const.prodMk continuous_id).continuousOn (fun w hw=>⟨hz,hw⟩)
    exact (hc.continuousAt (cap.isOpen.mem_nhds hz)).tendsto.mono_left nhdsWithin_le_nhds

/-- The sum of the actual opening, log-exterior and exponential pair
lifts is the physical conformal pair lift, with the chosen absolute
whole turn. The proof works on every cap whose log image fits one
local exponential neighborhood. -/
theorem composed_opening_good {e : PlaneRay} {s : ℝ} (hf : reciprocalDisk (e.trace s) s (e.inv s))
    {cap O : Window} (hcap : points cap⊆H) (hConn : IsConnected (points cap))
    (W : ℂ→ℂ) (hW : DifferentiableOn ℂ W (points cap)) (hWi : InjOn W (points cap))
    (hWR : MapsTo W (points cap) RightHalf) (z₀ : ℂ) (j : ℤ)
    (hMap : MapsTo (fun z=>Complex.exp (Psi e s (W z))+z₀) (points cap) (points O))
    {A L : ℂ→ℂ→ℝ}
    (hAc : ContinuousOn (Function.uncurry A) (points cap×ˢ points cap))
    (hA : ∀ u∈points cap,∀ v∈points cap,ArgOf (A u v) (dd W u v))
    (hAs : ∀ u∈points cap,∀ v∈points cap,A u v=A v u)
    (hL : PairLift RightHalf (Psi e s) L)
    (hLc : ContinuousOn (Function.uncurry L) (RightHalf×ˢ RightHalf))
    (hDiag : ∀ z∈RightHalf,L z z=phase e s z)
    {c : ℂ} {r : ℝ} (hroom : MapsTo (Psi e s∘W) (points cap) (ball c r))
    (hEc : ContinuousOn (Function.uncurry expTurn) (ball c r×ˢ ball c r))
    (hE : ∀ u∈ball c r,∀ v∈ball c r,ArgOf (expTurn u v) (dd Complex.exp u v))
    (hEs : ∀ u∈ball c r,∀ v∈ball c r,expTurn u v=expTurn v u) :
    let F (z : ℂ) := Complex.exp (Psi e s (W z))+z₀
    let B (u v : ℂ) := A u v+L (W u) (W v)+expTurn (Psi e s (W u)) (Psi e s (W v))+(j:ℝ)*fullTurn
    (⟨cap,F,B,fun z=>B z z⟩ : GateChart).good O := by
  let G := Psi e s∘W
  let F := fun z=>Complex.exp (G z)+z₀
  let B (u v : ℂ) := A u v+L (W u) (W v)+expTurn (G u) (G v)+(j:ℝ)*fullTurn
  have hG : DifferentiableOn ℂ G (points cap) := (differentiableOn_Psi hf).comp hW hWR
  have hGi : InjOn G (points cap) := (injOn_Psi hf).comp hWi hWR
  have hF : DifferentiableOn ℂ F (points cap) :=
    (Complex.differentiable_exp.differentiableOn.comp hG (fun z hz=>mem_univ _)).add_const z₀
  have hW2 : ContinuousOn (fun p : ℂ×ℂ=>(W p.1,W p.2)) (points cap×ˢ points cap) :=
    (hW.continuousOn.comp continuous_fst.continuousOn (fun p hp=>hp.1)).prodMk
      (hW.continuousOn.comp continuous_snd.continuousOn (fun p hp=>hp.2))
  have hG2 : ContinuousOn (fun p : ℂ×ℂ=>(G p.1,G p.2)) (points cap×ˢ points cap) :=
    (hG.continuousOn.comp continuous_fst.continuousOn (fun p hp=>hp.1)).prodMk
      (hG.continuousOn.comp continuous_snd.continuousOn (fun p hp=>hp.2))
  have hBc : ContinuousOn (Function.uncurry B) (points cap×ˢ points cap) :=
    ((hAc.add (hLc.comp hW2 (fun p hp=>⟨hWR hp.1,hWR hp.2⟩))).add
      (hEc.comp hG2 (fun p hp=>⟨hroom hp.1,hroom hp.2⟩))).add_const _
  have hLA (u v : ℂ) (hu : u∈RightHalf) (hv : v∈RightHalf) : ArgOf (L u v) (dd (Psi e s) u v) := by
    by_cases he : u=v
    · subst v;rw [dd,if_pos rfl,hDiag u hu];exact (phase_lift hf).2 u hu
    · have h := (hL.2 u hu v hv he).1
      rw [dd_eq_dslope,dslope_of_ne _ he.symm,slope_def_field]
      exact h
  have hLS (u v : ℂ) (hu : u∈RightHalf) (hv : v∈RightHalf) : L u v=L v u := by
    by_cases he : u=v
    · subst v;rfl
    · exact (hL.2 u hu v hv he).2
  apply good_of_full_lift hcap hConn hF hMap hBc
  · intro u hu v hv
    have h1 := N4_5X.argOf_mul (hA u hu v hv) (hLA (W u) (W v) (hWR hu) (hWR hv))
    have h2 := argOf_add_deck (N4_5X.argOf_mul h1 (hE (G u) (hroom hu) (G v) (hroom hv))) j
    -- The actual divided difference of each composition is a product.
    have hGe : dd G u v=dd (Psi e s) (W u) (W v)*dd W u v :=
      N5_3LiftTransport.dd_comp ((hW v hv).differentiableAt (cap.isOpen.mem_nhds hv))
        ((differentiableOn_Psi hf (W v) (hWR hv)).differentiableAt (isOpen_rightHalf.mem_nhds (hWR hv)))
        (fun hn=>hWi.ne hu hv hn)
    have hFe : dd F u v=dd Complex.exp (G u) (G v)*dd G u v := by
      rw [show F=(fun z=>Complex.exp z+z₀)∘G from rfl,
        N5_3LiftTransport.dd_comp ((hG v hv).differentiableAt (cap.isOpen.mem_nhds hv))
          (Complex.differentiable_exp.differentiableAt.add_const _) (fun hn=>hGi.ne hu hv hn),dd_translate]
    have hprod : dd W u v*dd (Psi e s) (W u) (W v)*dd Complex.exp (G u) (G v)=dd F u v := by
      rw [hFe,hGe]
      ring
    rwa [hprod] at h2
  · intro u hu v hv
    unfold B
    rw [hAs u hu v hv,hLS (W u) (W v) (hWR hu) (hWR hv),hEs (G u) (hroom hu) (G v) (hroom hv)]

end IGBlueprint.Lib.N27_5OpeningComposition

#print axioms IGBlueprint.Lib.N27_5OpeningComposition.argOf_add_deck
#print axioms IGBlueprint.Lib.N27_5OpeningComposition.good_of_full_lift
#print axioms IGBlueprint.Lib.N27_5OpeningComposition.composed_opening_good
