import IGBlueprint.Lib.N28_2RetainedOpeningRead
import IGBlueprint.Lib.N28_2OpeningExplicit
import IGBlueprint.Lib.N22_1LiftTransport

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N28_2
open IGBlueprint PlaneTurn N21_2 N22_1

/-- Arbitrarily many full turns preserve the exact physical opening,
its word, and the bank anchor; the real correction changes by the
single source period with its signed integer coefficient. -/
theorem opening_deck {p : Seed} (w v : ℝ) (z : ℂ) (R x : ℝ) (j : ℤ)
    (hR : 0<R) (hz : 8*R<z.im) :
    let o := before w v p.ρ z R x
    let O := before (w-2*π*j) (v-2*π*j) p.ρ z R x
    O.f=o.f ∧ O.inv=o.inv ∧ O.word=o.word ∧ (O.valid↔o.valid) ∧ (O.unforced↔o.unforced) ∧
      EqOn (O.correction p.q p.b) (fun u=>o.correction p.q p.b u-(j:ℝ)*p.r) (ball 0 (3*R)) := by
  intro o O
  have hP : O.poleImage=o.poleImage := by
    change cis (w-2*π*j)*star z/z=cis w*star z/z
    rw [N21_1.cis_sub_int]
  have hF : O.f=o.f := by funext u;simp [Opening.f,hP]
  have hInv : O.inv=o.inv := by funext u;simp [Opening.inv,hP]
  have hpv : O.pivot=o.pivot := (N29_2.pivot_fixed_target _ _ _ _ _ _).trans
    (N29_2.pivot_fixed_target _ _ _ _ _ _).symm
  have hgap : O.a.gap=o.a.gap := by
    funext i
    have hi : (i:Fin 1)=0 := Subsingleton.elim _ _
    subst i
    change (v-2*π*j)+2*π*((1:ℤ):ℝ)-(w-2*π*j)=v+2*π*((1:ℤ):ℝ)-w
    ring
  have hloc : O.location=o.location := by
    funext i
    have hi : (i:Fin 1)=0 := Subsingleton.elim _ _
    subst i
    unfold Opening.location
    rw [hInv]
    change (o.inv (cis (v-2*π*j))).re=(o.inv (cis v)).re
    rw [N21_1.cis_sub_int]
  have hρ : O.a.ρ=o.a.ρ := rfl
  have hword : O.word=o.word := by unfold Opening.word;rw [hgap,hpv,hloc,hρ];rfl
  have hlegal : O.a.legal↔o.a.legal := by unfold CircleWord.legal CircleWord.ordered;rw [hgap,hρ];rfl
  have hforce : ∀ i : Fin 1,cis (O.a.v i)=cis (o.a.v i) := by
    intro i
    have hi : i=0 := Subsingleton.elim _ _
    subst i
    exact N21_1.cis_sub_int v j
  have hvalid : O.valid↔o.valid := by
    unfold Opening.valid
    rw [hword,hP,hlegal]
    simp_rw [hforce]
  have hun : O.unforced↔o.unforced := by unfold Opening.unforced;rw [hgap,hpv];rfl
  refine ⟨hF,hInv,hword,hvalid,hun,?_⟩
  intro u hu
  obtain ⟨hL,hD⟩ := opening_logs_explicit w v p.ρ z R x hR hz
  obtain ⟨hL',hD'⟩ := opening_logs_explicit (w-2*π*j) (v-2*π*j) p.ρ z R x hR hz
  have hstrength : o.a.strength p.q=chi p.q+(2+p.ρ)/(2*Real.sqrt p.q) := by
    unfold CircleWord.strength;rw [total_reciprocal]
  have hstrength' : O.a.strength p.q=chi p.q+(2+p.ρ)/(2*Real.sqrt p.q) := by
    unfold CircleWord.strength;rw [total_reciprocal]
  rw [Opening.correction,Opening.correction,hstrength,hstrength',hL hu,hL' hu,hD hu,hD' hu]
  have he : (before (w-2*π*j) (v-2*π*j) p.ρ z R x).f=o.f := hF
  rw [he,r_eq]
  simp only [Complex.sub_im,Complex.sub_re,Complex.add_im,Complex.add_re,Complex.mul_im,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.ofReal_sub,Complex.ofReal_mul,
    mul_zero,zero_mul,mul_one,zero_add,add_zero,sub_zero,Complex.intCast_re,Complex.intCast_im]
  ring

/-- At any original record the absolute opening lift is the normalized
opening with exactly the integer of the actual stopped driver. Its
local cap field agrees with the normalized field reading of the
co-translated absolute regular field. -/
theorem absolute_recordCapRead {p : Seed} {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {z : ℂ} {R x : ℝ}
    (hR : 0<R) (hz : 8*R<z.im) (H : PlaneField) :
    let o := before (e.w s) (e.v s) p.ρ z R x
    let O := before (-e.U s) (-e.V s) p.ρ z R x
    O.inv=o.inv ∧ O.word=o.word ∧ (O.valid↔o.valid) ∧ (O.unforced↔o.unforced) ∧
      recordCapRead p e s O H=recordCapRead p e s o (shift H (-(e.index s:ℝ)*p.r)) := by
  intro o O
  have hi := index_spec e s
  have hW : -e.U s=e.w s-2*π*(e.index s:ℝ) := by unfold PlaneRay.w fullTurn at *;linarith
  have hV : -e.V s=e.v s-2*π*(e.index s:ℝ) := by unfold PlaneRay.V PlaneRay.v;linarith
  have hO : O=before (e.w s-2*π*(e.index s:ℝ)) (e.v s-2*π*(e.index s:ℝ)) p.ρ z R x := by
    dsimp [O];rw [←hW,←hV]
  obtain ⟨hF,hInv,hword,hvalid,hun,hcorr⟩ := opening_deck (p:=p) (e.w s) (e.v s) z R x (e.index s) hR hz
  rw [←hO] at hF hInv hword hvalid hun hcorr
  refine ⟨hInv,hword,hvalid,hun,?_⟩
  obtain ⟨hd,hij,hm⟩ := opening_chart (e.w s) (e.v s) p.ρ z R x hR hz
  have hsub : points (hCap (2*R))⊆ball (0:ℂ) (3*R) := fun u hu=>
    mem_ball_zero_iff.2 ((mem_of_points_hCap hu).2.trans (by linarith))
  have ha := (continuousOn_correction (e.w s) (e.v s) p.ρ z R x hR hz p.q p.b).mono hsub
  have hExt : N29_1.cutExteriorField p e s (shift H (-(e.index s:ℝ)*p.r))=
      shift (N29_1.cutExteriorField p e s H) (-(e.index s:ℝ)*p.r) := by
    unfold N29_1.cutExteriorField
    have hF := N21_3.isConformalBijection_chart hf
    have hfd : DifferentiableOn ℂ (localCoord (e.inv s)) (points punctured) := by rw [points_punctured];exact hF.1
    have hfi : InjOn (localCoord (e.inv s)) (points punctured) := by rw [points_punctured];exact hF.2.injOn
    refine pullAdd_shift_window hfd hfi (fun _ _=>trivial) ?_ H _
    rw [points_punctured]
    apply ((continuousOn_chartTerm hf p).comp hF.1.continuousOn ?_).neg
    rw [←exterior_eq hf];exact fun u hu=>⟨u,hu,rfl⟩
  rw [recordCapRead_comp hf hR hz,recordCapRead_comp hf hR hz,hExt,hF]
  -- The strengthened correction equality is exactly the same constant
  -- shift applied inside a conformal pullback.
  have h := PlaneTurn.pullAdd_shift hd hij hm ha 0 ((e.index s:ℝ)*p.r)
    (fun u hu=>hcorr (hsub hu)) (N29_1.cutExteriorField p e s H)
  rw [pullAdd_shift_window hd hij hm ha]
  simpa [shift_zero_window,zero_sub,neg_mul] using h

/-- The same integer correction identity holds on every physical
field window containing the entire cap image, including a retained
proper seam. -/
theorem recordCapRead_deck_window {p : Seed} {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {z : ℂ} {R x : ℝ}
    (hR : 0<R) (hz : 8*R<z.im) {U : Window} (H : Fld U)
    (hmap : MapsTo (localCoord (e.inv s)∘(before (e.w s) (e.v s) p.ρ z R x).f)
      (points (hCap (2*R))) (points U)) :
    let o := before (e.w s) (e.v s) p.ρ z R x
    let O := before (-e.U s) (-e.V s) p.ρ z R x
    recordCapRead p e s O H=recordCapRead p e s o (shift H (-(e.index s:ℝ)*p.r)) := by
  intro o O
  have hi := index_spec e s
  have hW : -e.U s=e.w s-2*π*(e.index s:ℝ) := by unfold PlaneRay.w fullTurn at *;linarith
  have hV : -e.V s=e.v s-2*π*(e.index s:ℝ) := by unfold PlaneRay.V PlaneRay.v;linarith
  obtain ⟨hF,_,_,_,_,hCorr⟩ := opening_deck (p:=p) (e.w s) (e.v s) z R x (e.index s) hR hz
  rw [←hW,←hV] at hF hCorr
  let f := localCoord (e.inv s)∘o.f
  let b := fun u=>o.correction p.q p.b u-e.chartTerm p s (f u)
  obtain ⟨ho,hoi,hom⟩ := opening_chart (e.w s) (e.v s) p.ρ z R x hR hz
  have hChart := N21_3.isConformalBijection_chart hf
  have hDiff : DifferentiableOn ℂ (localCoord (e.inv s)) (points punctured) := by rw [points_punctured];exact hChart.1
  have hInj : InjOn (localCoord (e.inv s)) (points punctured) := by rw [points_punctured];exact hChart.2.injOn
  have hfd : DifferentiableOn ℂ f (points (hCap (2*R))) := hDiff.comp ho hom
  have hfi : InjOn f (points (hCap (2*R))) := hInj.comp hoi hom
  have hfm : MapsTo f (points (hCap (2*R))) (e.exterior s) := by
    have h := show MapsTo (localCoord (e.inv s)) (points punctured) (e.exterior s) from by
      rw [points_punctured,←exterior_eq hf];exact fun u hu=>⟨u,hu,rfl⟩
    exact h.comp hom
  have hsub : points (hCap (2*R))⊆ball (0:ℂ) (3*R) := fun u hu=>
    mem_ball_zero_iff.2 ((mem_of_points_hCap hu).2.trans (by linarith))
  have hb : ContinuousOn b (points (hCap (2*R))) :=
    ((continuousOn_correction (e.w s) (e.v s) p.ρ z R x hR hz p.q p.b).mono hsub).sub
      ((continuousOn_chartTerm hf p).comp hfd.continuousOn hfm)
  unfold recordCapRead
  change pullAdd (hCap (2*R)) (localCoord (e.inv s)∘O.f)
    (fun u=>O.correction p.q p.b u-e.chartTerm p s ((localCoord (e.inv s)∘O.f) u)) H=
    pullAdd (hCap (2*R)) f b (shift H (-(e.index s:ℝ)*p.r))
  rw [show O.f=o.f from hF,pullAdd_shift_window hfd hfi hmap hb]
  have hRead := PlaneTurn.pullAdd_shift hfd hfi hmap hb 0 ((e.index s:ℝ)*p.r)
    (fun u hu=>show (O.correction p.q p.b u-e.chartTerm p s (f u))=b u-((e.index s:ℝ)*p.r) from by
      rw [hCorr (hsub hu)];dsimp [b];ring) H
  simpa [shift_zero_window,zero_sub,neg_mul] using hRead

end IGBlueprint.Lib.N28_2
