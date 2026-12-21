import IGBlueprint.Lib.N27_5OpeningAccess
import IGBlueprint.Lib.N27_5ExposedCollar

/-! Choose an actual free reciprocal opening for the selected rational
cut. Its entire protected physical collar is in the same common
component as the genuine continuation. The fixed dyadic opening
indices are those on which individual graph comparisons are imposed. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Classical Real

namespace IGBlueprint.Lib.N27_5PhysicalOpening
open N27_5SmallOpening N27_5OpeningAccess N21_3

/-- A reciprocal word whose actual gap lies in the closed interval
has the exact legal one-mark condition. -/
theorem reciprocal_legal {U X ρ : ℝ} (hX : X∈Icc 0 fullTurn) (hρ : -2<ρ) :
    (CircleWord.reciprocal (-U) (-(U+X)) ρ).legal := by
  let a := CircleWord.reciprocal (-U) (-(U+X)) ρ
  have hGap (i : Fin 1) : a.gap i=fullTurn-X := by
    have hi : i=0 := Subsingleton.elim _ _
    subst i
    change -(U+X)+2*π*((1:ℤ):ℝ)-(-U)=_
    unfold fullTurn
    push_cast
    ring
  refine ⟨⟨fun i j _=>(le_of_eq ((hGap i).trans (hGap j).symm)),fun i=>?_⟩,?_⟩
  · rw [hGap]
    exact ⟨sub_nonneg.2 hX.2,sub_le_self _ hX.1⟩
  · intro t _
    change -2<(∑ i : Fin 1,if a.gap i≤t then a.ρ i else 0) ∧
      -2<(∑ i : Fin 1,if t≤a.gap i then a.ρ i else 0)
    simp only [Fin.sum_univ_one,show a.ρ (0:Fin 1)=ρ from rfl]
    split_ifs <;> constructor <;> linarith

/-- The physical opening chart of the fixed stopped exterior. -/
def physical (e : PlaneRay) (q : ℝ) (z₀ : ℂ) (o : Opening) (u : ℂ) : ℂ :=
  chart (e.inv q) (o.f u)+z₀

/-- The actual dyadic free opening contains its own protected collar,
with its forward map and its exact graph-time coordinate on the same
old record. -/
structure Protected (e : PlaneRay) (q : ℝ) (z₀ : ℂ) (ρ : ℝ) (S : Set ℂ) where
  target : ℂ
  index : ℕ
  anchor : ℝ
  target_mem : target∈({I,-1+I}:Set ℂ)
  anchor_mem : anchor∈anchors (radius index)
  o : Opening
  o_eq : o=PlaneTurn.before (-e.U q) (-(e.U q+e.X q)) ρ target (radius index) anchor
  valid : o.valid
  free : o.unforced
  maps : MapsTo (physical e q z₀ o) (halfDisk (3*o.R)) S
  diff : DifferentiableOn ℂ (physical e q z₀ o) (halfDisk (3*o.R))
  inj : InjOn (physical e q z₀ o) (halfDisk (3*o.R))
  launch_limit : Tendsto (physical e q z₀ o) (𝓝[H] (0:ℂ)) (𝓝 (e.η q+z₀))

/-- On the genuine finite disk continuation the opening selection
satisfies all the required deterministic protected-collar geometry.
The selected target is fixed while only its dyadic radius shrinks. -/
theorem exists_protected {X : Type} {l : Filter X} [NeBot l]
    {e : PlaneRay} {q ρ : ℝ} (hE : e.atTip q) (hX : e.X q∈Icc 0 fullTurn) (hρ : -2<ρ)
    (z₀ : ℂ) {O K L S : Set ℂ} {x₀ : ℂ}
    (hO : IsOpen O) (hL : IsClosed L)
    (hK : K=(fun w : ℂ=>w+z₀) '' e.trace q)
    (hLaunch : e.η q+z₀∈O\\L) (hS : S=connectedComponentIn (O\\(K∪L)) x₀)
    {d : X→ℂ} (hD : ∀ᶠ u in l,d u∈D)
    (hT : Tendsto d l (𝓝 (cis (e.w q))))
    (hFuture : ∀ᶠ u in l,chart (e.inv q) (d u)+z₀∈S) :
    Nonempty (Protected e q z₀ ρ S) := by
  let w := -e.U q
  let v := -(e.U q+e.X q)
  have hw : cis w=cis (e.w q) := (N29_1.cis_neg_fracTurn _).symm
  obtain ⟨z,hz,hList⟩ := exists_opening_list (reciprocal_legal hX hρ)
  have hzI : 0<z.im := by
    rcases hz with rfl|hz1
    · simp
    · rw [mem_singleton_iff] at hz1;rw [hz1];simp
  obtain ⟨x,hx,hV,hF⟩ := hList 0
  let o₀ := PlaneTurn.before w v ρ z (radius 0) x
  let f₀ := physical e q z₀ o₀
  have hLim := physical_at_launch hE w v ρ z (radius 0) x hzI hw z₀
  have hLim' : Tendsto f₀ (𝓝[H] (0:ℂ)) (𝓝 (e.η q+z₀)) := hLim
  obtain ⟨δ,hδ,hδMap⟩ := Metric.mem_nhdsWithin_iff.1 (hLim'.eventually ((hO.sdiff hL).mem_nhds hLaunch))
  obtain ⟨n,hn⟩ := (radius_tendsto.eventually (Iio_mem_nhds (show 0<δ/3 by positivity))).exists
  obtain ⟨x',hx',hV',hF'⟩ := hList n
  let o := PlaneTurn.before w v ρ z (radius n) x'
  let f := physical e q z₀ o
  have hf : f=f₀ := rfl
  have hRoom : MapsTo f (halfDisk (3*o.R)) (O\\L) := by
    intro u hu
    rw [hf]
    apply hδMap
    exact ⟨ball_subset_ball (by dsimp [o];linarith) hu.2,hu.1⟩
  have hFo := opening_full_disk w v ρ z (radius n) x' hzI
  have hSmall : 8*o.R<z.im := hV'.2.2.1
  have hOmap : MapsTo o.f (halfDisk (3*o.R)) (puncDisc:Set ℂ) := by
    intro u hu
    have huH : u∈points hWin := hu.1
    have hD' := hFo.2.mapsTo huH
    rw [show points dWin=D from isOpen_ball.interior_eq] at hD'
    have hUZ : u≠z := by
      intro h
      have hn' := mem_ball_zero_iff.1 hu.2
      rw [h] at hn'
      linarith [Complex.im_le_norm z,hV'.2.1]
    have hz0 : z≠0 := fun h=>by simp [h] at hzI
    have hPole : o.poleImage≠0 := div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (star_ne_zero.2 hz0)) hz0
    exact ⟨hD',div_ne_zero (mul_ne_zero hPole (sub_ne_zero.2 hUZ))
      (PlaneTurn.sub_star_ne z hzI hu.1)⟩
  have hExt := isConformalBijection_chart hE.1
  have hDiff : DifferentiableOn ℂ f (halfDisk (3*o.R)) :=
    (hExt.1.comp (hFo.1.mono fun _ hz=>hz.1) hOmap).add_const z₀
  have hInj : InjOn f (halfDisk (3*o.R)) := by
    intro u hu v hv heq
    exact hFo.2.injOn hu.1 hv.1 (hExt.2.injOn (hOmap hu) (hOmap hv) (add_right_cancel heq))
  have hResidual : f '' halfDisk (3*o.R)⊆O\\(K∪L) := by
    rintro _ ⟨u,hu,rfl⟩
    have hO := hRoom hu
    refine ⟨hO.1,?_⟩
    rintro (hOwn|hOther)
    · rw [hK] at hOwn
      obtain ⟨y,hy,he⟩ := hOwn
      have hOutside := connectedComponentIn_subset _ _ (hExt.2.mapsTo (hOmap hu))
      exact hOutside ⟨y,hy,congrArg pt (add_right_cancel he)⟩
    · exact hO.2 hOther
  obtain ⟨_,hNext⟩ := future_opening w v ρ z (radius n) x' hzI (show 0<3*radius n by positivity)
    hD (hw.symm ▸ hT)
  have hNext' : ∀ᶠ u in l,o.inv (d u)∈halfDisk (3*o.R) ∧ o.f (o.inv (d u))=d u := hNext
  obtain ⟨u,hu,hPhys⟩ := (hNext'.and hFuture).exists
  have hMeet : f (o.inv (d u))∈S := by unfold f physical;rw [hu.2];exact hPhys
  have hConn : IsPreconnected (f '' halfDisk (3*o.R)) :=
    ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected.image f hDiff.continuousOn
  have hEq : connectedComponentIn (O\\(K∪L)) (f (o.inv (d u)))=S := by
    rw [hS] at hMeet ⊢
    exact (connectedComponentIn_eq hMeet).symm
  have hMap : MapsTo f (halfDisk (3*o.R)) S := image_subset_iff.1
    (hEq ▸ hConn.subset_connectedComponentIn (mem_image_of_mem _ hu.1) hResidual)
  exact ⟨⟨z,n,x',hz,hx',o,rfl,hV',hF',hMap,hDiff,hInj,hf.symm ▸ hLim'⟩⟩

end IGBlueprint.Lib.N27_5PhysicalOpening

#print axioms IGBlueprint.Lib.N27_5PhysicalOpening.reciprocal_legal
#print axioms IGBlueprint.Lib.N27_5PhysicalOpening.exists_protected
