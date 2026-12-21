import IGBlueprint.Lib.N27_5OrdinaryOpeningMean
import IGBlueprint.Lib.N29_1OpeningMeanBase

/-! Apply the exact earlier reciprocal opening logarithms to both
small free flanks of the actual live tip. The same normalized
opening is used throughout, and only a smaller deterministic
radius is selected after the force mark is known. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real Classical

namespace IGBlueprint.Lib.N27_5RegularOpeningRead
open N27_5OrdinaryOpeningMean

private theorem cis_ne_one_of_small {t : ℝ} (ht : |t|<fullTurn) (hn : t≠0) : cis t≠1 := by
  intro h
  obtain ⟨j,hj⟩ := (N21_1.cis_eq_one_iff t).1 h
  have hJ : j≠0 := by intro he;rw [he,Int.cast_zero,mul_zero] at hj;exact hn hj
  have h1 : (1:ℝ)≤|(j:ℝ)| := by rw [←Int.cast_abs];exact_mod_cast Int.one_le_abs hJ
  have hf : 0<fullTurn := by unfold fullTurn;positivity
  rw [hj,←show fullTurn=2*π from rfl,abs_mul,abs_of_pos hf] at ht
  nlinarith

/-- At a live reciprocal opening with a distinct force point,
the actual corrected disk mean has the two ordinary real flank
limits simultaneously on one small collar. This is obtained from
the exact tip-normalized logs, without choosing separate real
argument branches on the two sides. -/
theorem ordinary_free_opening_limit {k U X : ℝ} (hk : flowing k)
    (hX : X∈Ioo 0 fullTurn) (z : ℂ) (R x : ℝ)
    (hR : 0<R) (hz : 8*R<z.im) :
    let p := Seed.flow k 0 0
    let o := PlaneTurn.before (-U) (-(U+X)) p.ρ z R x
    ∃ δ>0,δ<3*R ∧ ∀ t∈Ioo (-δ) δ,t≠0→
      Tendsto (fun w=>o.a.harmonic p.q p.C (o.f w)+o.correction p.q p.b w)
        (𝓝[H] (t:ℂ)) (𝓝 (if t<0 then -lam k else lam k)) := by
  intro p o
  let Θ (t : ℝ) := (o.lift (t:ℂ)).im+U
  obtain ⟨hL,hD⟩ := N29_1.opening_log_specs (-U) (-(U+X)) p.ρ z R x hR hz
  obtain ⟨hMono,hZero,_⟩ := N29_1.opening_real_gap (-U) (-(U+X)) p.ρ z R x hR hz
  have hMono' : StrictMonoOn Θ (Ioo (-(3*R)) (3*R)) := by
    simpa [Θ,sub_neg_eq_add] using hMono
  have hZero' : Θ 0=0 := by simpa [Θ,sub_neg_eq_add] using hZero
  have hθc : ContinuousAt Θ 0 :=
    (continuous_im.continuousAt.comp
      ((hL.1.differentiableAt (ball_mem_nhds _ (by positivity))).continuousAt.comp
        continuous_ofReal.continuousAt)).add_const _
  have hN : ∀ᶠ t in 𝓝 (0:ℝ),Θ t∈Ioo (-X) (fullTurn-X) := by
    apply hθc.preimage_mem_nhds
    rw [hZero']
    exact isOpen_Ioo.mem_nhds ⟨by linarith [hX.1],by linarith [hX.2]⟩
  obtain ⟨ε,hε,hεN⟩ := Metric.eventually_nhds_iff.1 hN
  let δ := min (3*R) ε/2
  have hδ : 0<δ := by dsimp [δ];positivity
  have hδR : δ<3*R := by dsimp [δ];linarith [min_le_left (3*R) ε]
  have hδε : δ<ε := by dsimp [δ];linarith [min_le_right (3*R) ε]
  refine ⟨δ,hδ,hδR,?_⟩
  intro t ht ht0
  have htI : t∈Ioo (-(3*R)) (3*R) := by constructor <;> linarith [ht.1,ht.2,hδR]
  have h0I : (0:ℝ)∈Ioo (-(3*R)) (3*R) := ⟨by linarith,by linarith⟩
  have hnear := hεN (show dist t 0<ε by rw [Real.dist_eq,sub_zero,abs_lt];constructor <;> linarith [ht.1,ht.2,hδε])
  have hTneg : t<0→Θ t<0 := by
    intro h
    rw [←hZero']
    exact hMono' htI h0I h
  have hTpos : 0<t→0<Θ t := by
    intro h
    rw [←hZero']
    exact hMono' h0I htI h
  have htB : (t:ℂ)∈ball (0:ℂ) (3*R) := by
    rw [mem_ball_zero_iff,norm_real,Real.norm_eq_abs,abs_lt]
    exact htI
  obtain ⟨hRe,hF,hDarg⟩ := N29_1.opening_real_arguments (-U) (-(U+X)) p.ρ z R x hR hz t htI
  let θ := (o.lift (t:ℂ)).im
  have hΘ : θ+U=Θ t := rfl
  have hDriver : cis θ≠cis o.a.w := by
    intro he
    change cis θ=cis (-U) at he
    have hOne := (N21_1.cis_sub_eq_one_iff θ (-U)).2 he
    rw [sub_neg_eq_add,hΘ] at hOne
    have hSmall : |Θ t|<fullTurn := by rw [abs_lt];constructor <;> linarith [hnear.1,hnear.2,hX.1,hX.2]
    have hNot : Θ t≠0 :=
      (lt_or_gt_of_ne ht0).elim (fun h=>(hTneg h).ne) (fun h=>(hTpos h).ne')
    exact cis_ne_one_of_small hSmall hNot hOne
  have hForce (i : o.a.Idx) : cis θ≠cis (o.a.v i) := by
    intro he
    obtain ⟨n,hn⟩ := i
    change n<1 at hn
    have hn0 : n=0 := by omega
    subst n
    change cis θ=cis (-(U+X)) at he
    have hOne := (N21_1.cis_sub_eq_one_iff θ (-(U+X))).2 he
    rw [show θ-(-(U+X))=Θ t+X by rw [←hΘ];ring] at hOne
    have hPos : 0<Θ t+X := by linarith [hnear.1]
    have hSmall : |Θ t+X|<fullTurn := by rw [abs_of_pos hPos];linarith [hnear.2]
    exact cis_ne_one_of_small hSmall hPos.ne' hOne
  have hLc := (hL.1.differentiableAt (isOpen_ball.mem_nhds htB)).continuousAt
  have hDc := (hD.1.differentiableAt (isOpen_ball.mem_nhds htB)).continuousAt
  have hFc : ContinuousAt o.f (t:ℂ) :=
    (continuous_exp.continuousAt.comp hLc).congr
      ((isOpen_ball.mem_nhds htB).mono (fun w hw=>hL.2.2 w hw))
  have hCont := corrected_mean_continuous (p:=p) hFc hLc hDc hF hDriver hForce
  have hHeight : o.a.harmonic p.q p.C (o.f t)+o.correction p.q p.b t=
      (if t<0 then -lam k else lam k) := by
    obtain ⟨_,ha,hr,hb⟩ := ordinary_coeff hk.1
    have hCoef : (2+p.ρ)/(2*Real.sqrt k)=p.r/fullTurn := by
      rw [PlaneTurn.r_eq]
      unfold fullTurn
      change (2+p.ρ)/(2*Real.sqrt k)=(π*(2+p.ρ)/Real.sqrt k)/(2*π)
      field_simp [Real.pi_ne_zero,(Real.sqrt_pos.2 hk.1).ne']
      <;> ring
    have hS : o.a.strength p.q=p.a := by
      unfold CircleWord.strength
      rw [show o.a.total=p.ρ from PlaneTurn.total_reciprocal _ _ _,show p.q=k from rfl,hCoef,hr,ha]
      ring
    rw [hF,Opening.correction,hS,ha,hb,zero_mul,add_zero,hDarg,show p.q=k from rfl]
    change (CircleWord.reciprocal (-U) (-(U+X)) p.ρ).harmonic p.q p.C (cis θ)+
      (2*chi k*θ-chi k*(θ+π/2))=_
    rw [←add_sub_assoc]
    by_cases h : t<0
    · rw [if_pos h]
      exact ordinary_real_height hk hX false (by simp only [Bool.false_eq_true,if_false,hΘ];exact ⟨hnear.1,hTneg h⟩)
    · rw [if_neg h]
      exact ordinary_real_height hk hX true (by simp only [if_true,hΘ];exact ⟨hTpos (lt_of_le_of_ne (le_of_not_gt h) ht0.symm),hnear.2⟩)
  rw [←hHeight]
  exact hCont.tendsto.mono_left nhdsWithin_le_nhds

end IGBlueprint.Lib.N27_5RegularOpeningRead

#print axioms IGBlueprint.Lib.N27_5RegularOpeningRead.ordinary_free_opening_limit
