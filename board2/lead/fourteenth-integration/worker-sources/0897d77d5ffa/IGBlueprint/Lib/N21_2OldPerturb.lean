import IGBlueprint.Lib.N21_2Passive
import IGBlueprint.Lib.RMkFlow

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real NNReal ENNReal
namespace IGBlueprint.Lib.N21_2
open IGBlueprint GapPath

/-- An old point protected from both endpoints admits any sufficiently
small perturbation of its starting angle, uniformly on the whole interval. -/
theorem oldPoint_perturb {e : PlaneRay} {s t : ℝ} (hst : s≤t) (hU : Continuous e.U)
    {g : ℝ→ℝ} {δ : ℝ} (hδ : 0<δ) (hδπ : δ<π)
    (hg : ∀ u∈Icc s t,g u+e.U u∈Icc δ (fullTurn-δ) ∧
      HasDerivWithinAt g (Real.cot ((g u+e.U u)/2)) (Icc s t) u)
    (x : ℝ) (hx : |x-(g s+e.U s)|<δ/2) :
    ∃ f : ℝ→ℝ, f s+e.U s=x ∧
      ∀ u∈Icc s t, f u+e.U u∈Ioo 0 fullTurn ∧
        HasDerivWithinAt f (Real.cot ((f u+e.U u)/2)) (Icc s t) u ∧
        |f u-g u|≤|x-(g s+e.U s)| := by
  let b := gDrift 1 0 (δ/2)
  have hε : 0<δ/2 := by linarith
  have hεπ : δ/2<π := by linarith [Real.pi_pos]
  have hb : Admissible b := admissible_gDrift zero_le_one hε hεπ
  let w (v : ℝ) := e.U (s+v)
  have hw : Continuous w := hU.comp (continuous_const.add continuous_id)
  have hT : 0≤t-s := sub_nonneg.mpr hst
  let G (v : ℝ) := g (s+v)
  have hmaps : MapsTo (fun v : ℝ=>s+v) (Icc 0 (t-s)) (Icc s t) :=
    fun v hv => ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have hG (v : ℝ) (hv : v∈Icc 0 (t-s)) :
      HasDerivWithinAt G (b (G v+w v)) (Icc 0 (t-s)) v := by
    have hi := (hg (s+v) (hmaps hv)).1
    have hi' : G v+w v∈Icc (δ/2) (2*π-δ/2) :=
      ⟨by dsimp [G,w]; linarith [hi.1],by dsimp [G,w]; unfold fullTurn at hi; linarith [hi.2]⟩
    have hd := (hg (s+v) (hmaps hv)).2.comp v ((hasDerivAt_id v).const_add s).hasDerivWithinAt hmaps
    rw [show b (G v+w v)=Real.cot ((G v+w v)/2) by change gDrift 1 0 (δ/2) (G v+w v)=_; rw [gDrift_of_mem hi']; ring]
    simpa only [G,w,Function.comp_def,mul_one] using hd
  have hG0 : G 0=g s := by simp [G]
  have hread := uncSol_eq_of_sol hb hw hG0 hG
  let f (u : ℝ) := uncSol b (x-e.U s) w (u-s)
  have hf0 : f s+e.U s=x := by simp [f,uncSol_zero hb hw]
  refine ⟨f,hf0,?_⟩
  intro u hu
  have huv : u-s∈Icc 0 (t-s) := ⟨sub_nonneg.mpr hu.1,by linarith [hu.2]⟩
  have hbound := IGBlueprint.Lib.RMk.abs_pathSol_sub_le hb (antitone_gDrift zero_le_one hε hεπ.le) hw
    (x-e.U s) (g s) huv.1
  rw [pathSol,pathSol,hread _ huv] at hbound
  have hdiff : |f u-g u|≤|x-(g s+e.U s)| := by
    simp only [G,show s+(u-s)=u by ring] at hbound
    have heq : x-e.U s-g s=x-(g s+e.U s) := by ring
    rw [heq] at hbound
    exact (by simpa only [f,add_sub_add_right_eq_sub] using hbound)
  have hi := (hg u hu).1
  have hband : f u+e.U u∈Icc (δ/2) (2*π-δ/2) := by
    unfold fullTurn at hi
    have ha := abs_lt.mp (hdiff.trans_lt hx)
    exact ⟨by linarith [hi.1,ha.1],by linarith [hi.2,ha.2]⟩
  refine ⟨⟨by linarith [hband.1],by unfold fullTurn; linarith [hband.2]⟩,?_,hdiff⟩
  have hrs : MapsTo (fun v : ℝ=>v-s) (Icc s t) (Icc 0 (t-s)) :=
    fun v hv => ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have hd := (uncSol_hasDerivWithinAt (x:=x-e.U s) hb hw hT (u-s) huv).comp u
    ((hasDerivAt_id u).sub_const s).hasDerivWithinAt hrs
  have he : pathSol b (x-e.U s) w (u-s)=f u+e.U u := by simp [pathSol,f,w]
  rw [he,show b (f u+e.U u)=Real.cot ((f u+e.U u)/2) by change gDrift 1 0 (δ/2) (f u+e.U u)=_; rw [gDrift_of_mem hband]; ring] at hd
  simpa only [f,Function.comp_def,id_eq,mul_one] using hd

end IGBlueprint.Lib.N21_2
