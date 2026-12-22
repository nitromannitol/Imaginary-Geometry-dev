import IGBlueprint.Lib.N24_3UniformMappedOldArc

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal Real
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

/-- A uniformly approximated separated circular track is a genuine
old-point track. The uniform radial vector field bound is a consequence
of compact separation, and a single deterministic shift of the
approximating sequence supplies the dominated convergence hypothesis. -/
theorem oldPoint_of_uniform_radial_limits {e : PlaneRay} {s t : ℝ} (hst : s< t)
    {g : ℝ→ℝ} (hgc : ContinuousOn g (Icc s t))
    (hU : ContinuousOn e.U (Icc s t))
    (hgap : ∀ u∈Icc s t,g u+e.U u∈Ioo 0 fullTurn)
    {z : ℕ→ℂ} {Y : ℕ→ℝ→ℂ}
    (hsol : ∀ n,DiskSol (e.inward s).W (t-s).toNNReal (z n) (Y n))
    (hY : ∀ n,MapsTo (Y n) (Icc 0 (t-s)) D)
    (hlim : ∀ ε>0,∀ᶠ n in atTop,∀ u∈Icc 0 (t-s),
      dist (Y n u) (cis (g (s+u)+e.U s-fracTurn (e.U s)))<ε) :
    e.oldPoint s t (g s+e.U s) (g t+e.U t) := by
  let T := (t-s).toNNReal
  let W := (e.inward s).W
  let c := e.U s-fracTurn (e.U s)
  let θ := fun u : ℝ=>g (s+u)+c
  have hT : (T:ℝ)=t-s := Real.coe_toNNReal _ (sub_nonneg.2 hst.le)
  have hmaps : MapsTo (fun u : ℝ=>s+u) (Icc 0 (T:ℝ)) (Icc s t) := by
    intro u hu
    rw [hT] at hu
    exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hWeq (u : ℝ) (hu : 0≤ u) : W u.toNNReal=c-e.U (s+u) := by
    change -fracTurn (e.U s)-(e.U (s+(u.toNNReal:ℝ))-e.U s)=_
    rw [Real.coe_toNNReal _ hu]
    dsimp [c]
    ring
  have hθc : ContinuousOn θ (Icc 0 (T:ℝ)) :=
    (hgc.comp (continuous_const.add continuous_id).continuousOn hmaps).add continuousOn_const
  have hWc : ContinuousOn (fun u : ℝ=>W u.toNNReal) (Icc 0 (T:ℝ)) :=
    (continuousOn_const.sub (hU.comp (continuous_const.add continuous_id).continuousOn hmaps)).congr
      (fun u hu=>hWeq u hu.1)
  have hsine (u : ℝ) (hu : u∈Icc 0 (T:ℝ)) : 0<Real.sin ((θ u-W u.toNNReal)/2) := by
    rw [hWeq u hu.1]
    have he : (θ u-(c-e.U (s+u)))/2=(g (s+u)+e.U (s+u))/2 := by dsimp [θ];ring
    rw [he]
    have hh := hgap _ (hmaps hu)
    unfold fullTurn at hh
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hh.1]) (by linarith [hh.2])
  have hlim' : ∀ ε>0,∀ᶠ n in atTop,∀ u∈Icc 0 (T:ℝ),
      dist (Y n u) (cis (θ u))<ε := by
    intro ε hε
    simpa [hT,θ,c,sub_eq_add_neg,add_assoc] using hlim ε hε
  obtain ⟨N,M,hbound⟩ := radial_uniform_bound_after_shift hθc hWc hsine
    (by simpa [hT] using hY) hlim'
  apply oldPoint_of_radial_limits hst hgc hU hgap
    (z:=fun n=>z (n+N)) (Y:=fun n=>Y (n+N))
    (fun n=>hsol (n+N))
  · intro u hu
    apply Metric.tendsto_atTop.2
    intro ε hε
    obtain ⟨n₀,hn₀⟩ := eventually_atTop.1 (hlim ε hε)
    exact ⟨n₀,fun n hn=>hn₀ (n+N) (hn.trans (Nat.le_add_right _ _)) u hu⟩
  · exact ⟨M,by simpa [hT] using hbound⟩

end IGBlueprint.Lib.N24_3
