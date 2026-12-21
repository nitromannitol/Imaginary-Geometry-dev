import IGBlueprint.Lib.N28_2RemoteChartCorrection
import IGBlueprint.Lib.N28_2NormalizedPairLog

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N29_1

/-- Construct the actual normalized log-coordinate divided
 differences of a physical chart along a full initially live path.
The same real lift works at every compact cut. -/
theorem chart_log_secants {I J : Set ℝ} {U : Set ℂ}
    (hI : IsOpen I) (hJ : IsOpen J) (hIn : I.Nonempty)
    (hId : ∀ t∈I,Iic t⊆I) (hJd : ∀ t∈J,Iic t⊆J)
    {a b : ℝ→ℂ} {R : ℝ→ℝ}
    (ha : ContinuousOn a I) (hb : ContinuousOn b J)
    (hai : InjOn a I) (hbi : InjOn b J)
    (ha0 : Tendsto (Complex.re∘a) atBot atBot) (hb0 : Tendsto (Complex.re∘b) atBot atBot)
    (hR : ContinuousOn R I) (hRm : StrictMonoOn R I) (hRJ : MapsTo R I J)
    (hR0 : Tendsto R atBot atBot)
    (hU : IsOpen U) (hUC : IsSimplyConnected U) {x : ℂ} (hx : x∈U)
    {F : ℂ→ℂ} (hF : DifferentiableOn ℂ F U) (hFi : InjOn F U)
    (haU : MapsTo (fun t=>Complex.exp (a t)+x) I U)
    (hPos : ∀ t∈I,Complex.exp (b (R t))=F (Complex.exp (a t)+x)-F x) :
    ∃ Φ : ℂ→ℂ,let V := {z | Complex.exp z+x∈U}
      DifferentiableOn ℂ Φ V ∧ InjOn Φ V ∧
      (∀ z∈V,Complex.exp (Φ z)=F (Complex.exp z+x)-F x) ∧
      (∀ t∈I,b (R t)=Φ (a t)) ∧
      ∃ L : ℝ→ℝ→ℝ,ContinuousOn (Function.uncurry L) (I×ˢI) ∧
        (∀ s∈I,∀ t∈I,ArgOf (L s t) (N4_2.dd Φ (a s) (a t))) ∧
        (∀ s∈I,∀ t∈I,s<t→logSecants J b (R s) (R t)=logSecants I a s t+L s t) ∧
        (∀ᶠ s in atBot,L s s=(deriv Φ (a s)).arg ∧ |L s s|<Real.pi/2) := by
  obtain ⟨K,hK,hKe⟩ := centered_chart_log hU hUC hF hFi hx
  have hIc : Convex ℝ I := convex_iff_ordConnected.2 ⟨fun u hu v hv w hw=>hId v hv hw.2⟩
  obtain ⟨n,hn⟩ := actual_relative_log_path hIc.isPreconnected hIn ha (hb.comp hR hRJ)
    hK.continuousOn haU hKe hPos
  let d : ℂ := (n:ℂ)*(2*Real.pi)*Complex.I
  let C := fun z=>K (Complex.exp z+x)+d
  let Φ := fun z=>z+C z
  let V := {z : ℂ|Complex.exp z+x∈U}
  have hV : IsOpen V := hU.preimage (Complex.continuous_exp.add continuous_const)
  have hC : DifferentiableOn ℂ C V := (hK.comp (Complex.differentiable_exp.differentiableOn.add
    differentiableOn_const) (fun _ hz=>hz)).add differentiableOn_const
  have hΦ : DifferentiableOn ℂ Φ V := differentiableOn_id.add hC
  have hE (z : ℂ) (hz : z∈V) : Complex.exp (Φ z)=F (Complex.exp z+x)-F x := by
    have hne : Complex.exp z+x≠x := by
      intro he
      exact Complex.exp_ne_zero _ (add_right_cancel (he.trans (zero_add x).symm))
    rw [Φ,C,Complex.exp_add,Complex.exp_add,hKe _ hz,d,mul_assoc,
      Complex.exp_int_mul_two_pi_mul_I,mul_one,N4_2.dd,if_neg hne,add_sub_cancel_right,
      mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  have hΦi : InjOn Φ V := by
    intro u hu v hv huv
    have h := congrArg Complex.exp huv
    rw [hE u hu,hE v hv] at h
    have hExp := add_right_cancel (hFi hu hv (sub_right_inj.mp h))
    have hCeq : C u=C v := by simp [C,hExp]
    exact add_right_cancel (by simpa only [Φ,hCeq] using huv)
  have hRead (t : ℝ) (ht : t∈I) : b (R t)=Φ (a t) := by
    simpa only [Φ,C,d,add_assoc] using hn t ht
  let Q := fun p : ℝ×ℝ=>N4_2.dd Φ (a p.1) (a p.2)
  have haV : MapsTo a I V := haU
  have hPair : MapsTo (fun p : ℝ×ℝ=>(a p.1,a p.2)) (I×ˢI) (V×ˢV) :=
    fun p hp=>⟨haV hp.1,haV hp.2⟩
  have hQ : ContinuousOn Q (I×ˢI) := (N4_2.continuousOn_dd hV hΦ).comp
    ((ha.comp continuous_fst.continuousOn (fun p hp=>hp.1)).prodMk
      (ha.comp continuous_snd.continuousOn (fun p hp=>hp.2))) hPair
  have hNz (p : ℝ×ℝ) (hp : p∈I×ˢI) : Q p≠0 := by
    unfold Q N4_2.dd
    split_ifs with he
    · exact QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn hV hΦ hΦi (haV hp.2)
    · exact div_ne_zero (sub_ne_zero.2 (hΦi.ne (haV hp.1) (haV hp.2) he)) (sub_ne_zero.2 he)
  obtain ⟨c,hc⟩ := remote_chart_derivative hU hK hx d
  have hP (t : ℝ) (ht : t∈I) : ∃ m≤t,∀ u≤m,∀ v,u≤v→v≤t→0<(Q (u,v)).re := by
    have hSub := hId t ht
    obtain ⟨M,hM,hB⟩ := bounded_chart_correction hU hK.continuousOn hx d
      (ha.mono hSub) (fun u hu=>haU (hSub hu)) ha0
    exact positive_past_chart_dd (fun _=>rfl) ha0 (fun z hz=>(hc z hz).1)
      (fun z hz=>(hc z hz).2) (ha.mono hSub) (hai.mono hSub) hM hB
  obtain ⟨L,hL,hLa,hL0,hDiag⟩ := normalized_pair_log hI hIn hId hQ hNz hP
  have hArg (s : ℝ) (hs : s∈I) (t : ℝ) (ht : t∈I) (hst : s<t) :
      ArgOf (L s t) ((b (R t)-b (R s))/(a t-a s)) := by
    have h := hLa (s,t) ⟨hs,ht⟩
    change ArgOf (L s t) (N4_2.dd Φ (a s) (a t)) at h
    rw [N4_2.dd,if_neg (hai.ne hs ht hst.ne),←hRead s hs,←hRead t ht,←neg_div_neg_eq,
      neg_sub,neg_sub] at h
    exact h
  refine ⟨Φ,hΦ,hΦi,hE,hRead,L,hL,fun s hs t ht=>hLa (s,t) ⟨hs,ht⟩,?_,?_⟩
  · intro s hs t ht hst
    exact log_secants_covariant hI hJ hId hJd hIn ha hb hai hbi ha0 hb0 hR hRm hRJ hR0 L
      (hL.mono (fun p hp=>⟨hp.1,hp.2.1⟩)) hArg hL0 ht hst
  · obtain ⟨t,ht⟩ := hIn
    obtain ⟨m,hm,hM⟩ := hP t ht
    filter_upwards [hDiag,eventually_le_atBot m] with s hs hsm
    have h := hM s hsm s le_rfl (hsm.trans hm)
    have he : L s s=(deriv Φ (a s)).arg := by simpa [Q,N4_2.dd] using hs
    refine ⟨he,?_⟩
    rw [hs]
    exact Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h)

end IGBlueprint.Lib.N28_2
