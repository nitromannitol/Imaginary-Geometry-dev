import IGBlueprint.Lib.N24_3ConjugateOldSol

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal Real
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

/-- The precise angular track of an old point, in the original
inward radial word at the chosen initial cut. -/
theorem old_track_colHyp {e : PlaneRay} {s t : ℝ} (hst : s< t)
    (hU : ContinuousOn e.U (Icc s t)) {g : ℝ→ℝ}
    (hg : ∀ u∈Icc s t,g u+e.U u∈Ioo 0 fullTurn ∧
      HasDerivWithinAt g (Real.cot ((g u+e.U u)/2)) (Icc s t) u) :
    N20_2.ColHyp (e.inward s).W
      (fun u=>g (s+u)+e.U s-fracTurn (e.U s)) (t-s).toNNReal := by
  let T := (t-s).toNNReal
  let c := e.U s-fracTurn (e.U s)
  let θ := fun u : ℝ=>g (s+u)+c
  let W := (e.inward s).W
  have hT : (T:ℝ)=t-s := Real.coe_toNNReal _ (sub_nonneg.2 hst.le)
  have hm : MapsTo (fun u : ℝ=>s+u) (Icc 0 (T:ℝ)) (Icc s t) := by
    intro u hu
    rw [hT] at hu
    exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hWeq (u : ℝ) (hu : 0≤ u) : W u.toNNReal=c-e.U (s+u) := by
    change -fracTurn (e.U s)-(e.U (s+(u.toNNReal:ℝ))-e.U s)=_
    rw [Real.coe_toNNReal _ hu]
    dsimp [c]
    ring
  have hWc : ContinuousOn (fun u : ℝ=>W u.toNNReal) (Icc 0 (T:ℝ)) :=
    (continuousOn_const.sub (hU.comp (continuous_const.add continuous_id).continuousOn hm)).congr
      (fun u hu=>hWeq u hu.1)
  have hθder (u : ℝ) (hu : u∈Icc 0 (T:ℝ)) :
      HasDerivWithinAt θ (-Real.cot ((W u.toNNReal-θ u)/2)) (Icc 0 (T:ℝ)) u := by
    have hd := ((hg _ (hm hu)).2.scomp u ((hasDerivAt_id u).const_add s).hasDerivWithinAt hm).add_const c
    rw [hWeq u hu.1]
    have he : (c-e.U (s+u)-θ u)/2= -((g (s+u)+e.U (s+u))/2) := by dsimp [θ];ring
    rw [he,Real.cot_eq_cos_div_sin,Real.cos_neg,Real.sin_neg,div_neg,neg_neg]
    simpa [θ,Real.cot_eq_cos_div_sin] using hd
  have hsin (u : ℝ) (hu : u∈Icc 0 (T:ℝ)) : 0<Real.sin ((θ u-W u.toNNReal)/2) := by
    rw [hWeq u hu.1]
    have he : (θ u-(c-e.U (s+u)))/2=(g (s+u)+e.U (s+u))/2 := by dsimp [θ];ring
    rw [he]
    have hh := (hg _ (hm hu)).1
    unfold fullTurn at hh
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hh.1]) (by linarith [hh.2])
  have he : (fun u=>g (s+u)+e.U s-fracTurn (e.U s))=θ := by funext u;dsimp [θ,c];ring
  rw [he]
  exact ⟨T.coe_nonneg,hWc,hθder,hsin⟩

/-- Exact old-point preservation follows once the actual increments
and the moving circle lift are conjugate. The proof transports
surviving disk solutions and then recovers the target boundary ODE. -/
theorem old_track_chart_transport {e e' : PlaneRay} {s t s' t' : ℝ}
    (hst : s< t) (hst' : s'< t')
    {g g' : ℝ→ℝ} (hU : ContinuousOn e.U (Icc s t))
    (hg : ∀ u∈Icc s t,g u+e.U u∈Ioo 0 fullTurn ∧
      HasDerivWithinAt g (Real.cot ((g u+e.U u)/2)) (Icc s t) u)
    (hU' : ContinuousOn e'.U (Icc s' t')) (hg' : ContinuousOn g' (Icc s' t'))
    (hgap' : ∀ v∈Icc s' t',g' v+e'.U v∈Ioo 0 fullTurn)
    (σ : ℝ ≃o ℝ) (hσ₀ : σ 0=0) (hσT : σ (t-s)=t'-s')
    {A : ℝ→ℂ→ℂ} (hA : ∀ u∈Icc 0 (t-s),MapsTo (A u) D D)
    (hgen : ∀ v : ℝ≥0,v≤(t'-s').toNNReal→ diskGenerated (e'.inward s').W v)
    (hconj : ∀ u∈Icc 0 (t-s),∀ w∈D,
      radialInv (e'.inward s').W (σ u).toNNReal (A u w)=
        A 0 (radialInv (e.inward s).W u.toNNReal w))
    (hAc : ContinuousOn (fun x : ℝ× ℂ=>A x.1 x.2) (Icc 0 (t-s)×ˢclosure D))
    (hangle : ∀ u∈Icc 0 (t-s),
      A u (cis (g (s+u)+e.U s-fracTurn (e.U s)))=
        cis (g' (s'+σ u)+e'.U s'-fracTurn (e'.U s'))) :
    e'.oldPoint s' t' (g' s'+e'.U s') (g' t'+e'.U t') := by
  let T := (t-s).toNNReal
  let T' := (t'-s').toNNReal
  have hT : (T:ℝ)=t-s := Real.coe_toNNReal _ (sub_nonneg.2 hst.le)
  have hT' : (T':ℝ)=t'-s' := Real.coe_toNNReal _ (sub_nonneg.2 hst'.le)
  let b := fun u=>cis (g (s+u)+e.U s-fracTurn (e.U s))
  let b' := fun v=>cis (g' (s'+v)+e'.U s'-fracTurn (e'.U s'))
  obtain ⟨z,y,hy,hlim⟩ := exists_uniform_old_arc_sequence (old_track_colHyp hst hU hg)
  have hK : IsCompact (closure D) := by rw [show (D:Set ℂ)=Metric.ball 0 1 from rfl,closure_ball _ one_ne_zero];exact isCompact_closedBall _ _
  have hbm : MapsTo b (Icc 0 (T:ℝ)) (closure D) :=
    fun u _=>N20_2.mem_closure_D (norm_cis _)
  have hym : ∀ᶠ n in atTop,MapsTo (y n) (Icc 0 (T:ℝ)) (closure D) :=
    Eventually.of_forall fun n u hu=>subset_closure ((hy n).2.1 hu)
  obtain ⟨Y,hY,hYlim⟩ := conjugate_uniform_diskSol (T:=T) (U:=T') σ hσ₀
    (by rw [hT,hT'];exact hσT) (by simpa [hT] using hA) hgen
    (by simpa [hT] using hconj) hK (by simpa [hT] using hAc)
    hy hbm hym hlim (show ∀ u∈Icc 0 (T:ℝ),b' (σ u)=A u (b u) from fun u hu=>by
      rw [hT] at hu; exact (hangle u hu).symm)
  exact oldPoint_of_uniform_radial_limits hst' hg' hU' hgap' hY
    (fun n=>by simpa [hT'] using (hY n).2.1) (by simpa [b',hT'] using hYlim)

end IGBlueprint.Lib.N24_3
