import IGBlueprint.Lib.N25_6ExteriorAnchorSew
import IGBlueprint.Lib.N25_6ArbitraryAimedPhase

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N21_3 N29_1 QuantumZipper

/-- The positive representative of any non-driver circle point lies
strictly between the actual driver and one full turn above it. -/
theorem positive_circle_representative {p : ℂ} (hp : ‖p‖=1) {W : ℝ} (hne : p≠cis W) :
    ∃ a : ℝ,a-W∈Ioo 0 fullTurn∧cis a=p := by
  let v:=p*cis (-W)
  have hv : ‖v‖=1:=by simp [v,hp,norm_mul,norm_cis]
  have hv1 : v≠1 := by
    intro he
    apply hne
    have h:=congrArg (fun z=>z*cis W) he
    have h0 : cis 0 = 1 := by simp [cis]
    simpa [v,mul_assoc,←N21_2.cis_add,h0] using h
  have hcis : cis (Complex.arg v)=v := by
    have h:=Complex.norm_mul_exp_arg_mul_I v
    simpa [hv,cis] using h
  have hvarg : Complex.arg v≠0 := by
    intro h
    apply hv1
    rw [h] at hcis
    simpa [cis] using hcis.symm
  let b:=if 0<Complex.arg v then Complex.arg v else Complex.arg v+fullTurn
  have hb : b∈Ioo 0 fullTurn := by
    dsimp [b]
    split_ifs with h
    · exact ⟨h,by unfold fullTurn;linarith [Complex.arg_le_pi v,Real.pi_pos]⟩
    · exact ⟨by unfold fullTurn;linarith [Complex.neg_pi_lt_arg v,Real.pi_pos],by linarith [lt_of_le_of_ne (le_of_not_gt h) hvarg]⟩
  have hbarg : cis b=v := by
    dsimp [b]
    split_ifs
    · exact hcis
    · rw [N21_2.cis_add,hcis]
      simp [fullTurn,cis]
  refine ⟨W+b,by convert hb using 1 <;> ring,?_⟩
  rw [N21_2.cis_add,hbarg]
  dsimp [v]
  rw [←mul_assoc,mul_comm (cis W) p,mul_assoc,←N21_2.cis_add]
  simp [cis]

/-- A genuine protected old bank gives the actual reflected circle
representative at every intervening cut. The old physical point is
never the later tip, so the driver angle is excluded. This uses the
unit-modulus reflection on the common upper collar, without assuming
any differentiability of the physical old trace. -/
theorem old_anchor_reflection {e : PlaneRay} (he : e.generated)
    {u R r : ℝ} (hr : 0<r) {f : ℂ→ℂ}
    (hfd : DifferentiableOn ℂ f (ball (R:ℂ) r∩H))
    (hmap : MapsTo f (ball (R:ℂ) r∩H) (e.exterior u))
    (hbank : ∀ a:ℝ,(a:ℂ)∈ball (R:ℂ) r→
      ∃ y∈pt '' e.trace u,Tendsto (pt∘f) (𝓝[H] (a:ℂ)) (𝓝 y))
    {y : Sph} (hy : Tendsto (pt∘f) (𝓝[H] (R:ℂ)) (𝓝 y))
    (hTip : y≠pt (e.η u)) :
    ∃ a : ℝ,a+e.U u∈Ioo 0 fullTurn∧
      Tendsto (e.jCoord u∘f) (𝓝[H] (R:ℂ)) (𝓝[D] (cis a)) := by
  have ht := N24_5Ray.atTip_of_generated he u
  let j:=e.jCoord u∘f
  have hjd : DifferentiableOn ℂ j (ball (R:ℂ) r∩H):=(differentiableOn_jCoord ht.1).comp hfd hmap
  have hjm : MapsTo j (ball (R:ℂ) r∩H) puncDisc:=fun z hz=>jCoord_mem ht.1 (hmap hz)
  have hlim (a:ℝ) (ha:(a:ℂ)∈ball (R:ℂ) r) : Tendsto (fun w=>‖j w‖) (𝓝[H] (a:ℂ)) (𝓝 1) := by
    obtain ⟨v,hv,hvL⟩:=hbank a ha
    have hE : ∀ᶠ w in 𝓝[H] (a:ℂ),f w∈e.exterior u:=by
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (isOpen_ball.mem_nhds ha)] with w hw hwB
      exact hmap ⟨hwB,hw⟩
    exact reciprocal_norm_limit ht.1 hv hE hvL
  obtain ⟨J,hJd,hJe,hJr⟩:=N4_1BVReflect.disk_extension_of_norm_limit hr hjd
    (fun z hz=>(hjm hz).2) hlim
  have hJnorm := hJr (R:ℂ) (mem_ball_self hr) (by simp)
  have hJL : Tendsto j (𝓝[H] (R:ℂ)) (𝓝 (J R)) := by
    refine ((hJd.continuousOn.continuousAt (ball_mem_nhds _ hr)).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (ball_mem_nhds _ hr)] with w hw hwB
    exact hJe ⟨hwB,hw⟩
  have hJLD : Tendsto j (𝓝[H] (R:ℂ)) (𝓝[D] (J R)) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨hJL,?_⟩
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (ball_mem_nhds _ hr)] with w hw hwB
    exact (hjm ⟨hwB,hw⟩).1
  haveI : NeBot (𝓝[H] (R:ℂ)) := mem_closure_iff_nhdsWithin_neBot.1 (by change (R:ℂ) ∈ closure {z : ℂ | 0 < z.im}; rw [Complex.closure_setOfPred_lt_im]; simp)
  have hptL:=OnePoint.continuous_coe.continuousAt.tendsto.comp hJL
  have hptD : Tendsto (pt∘j) (𝓝[H] (R:ℂ)) (𝓝[disc] (pt (J R))) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨hptL,?_⟩
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (ball_mem_nhds _ hr)] with w hw hwB
    exact ⟨j w,(hjm ⟨hwB,hw⟩).1,rfl⟩
  have hJR : pt (J R)∈closure disc := mem_closure_iff_nhdsWithin_neBot.2 hptD.neBot
  have hChart : e.inv u (pt (J R))=y := by
    have hL: Tendsto (e.inv u∘pt∘j) (𝓝[H] (R:ℂ)) (𝓝 (e.inv u (pt (J R)))) :=
      (ht.1.1.2 _ hJR).tendsto.comp (hptD.mono_right (nhdsWithin_mono _ subset_closure))
    apply tendsto_nhds_unique _ hy
    refine hL.congr' ?_
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (ball_mem_nhds _ hr)] with w hw hwB
    change e.inv u (pt (e.jCoord u (f w)))=pt (f w)
    rw [chart_spec ht.1 (show e.jCoord u (f w) ∈ (puncDisc : Set ℂ) from hjm ⟨hwB,hw⟩),chart_jCoord ht.1 (hmap ⟨hwB,hw⟩)]
  have hn : J R≠cis (-e.U u) := by
    intro h
    apply hTip
    rw [←hChart,h,←cis_neg_fracTurn,←PlaneRay.w,←cpt]
    exact ht.2
  obtain ⟨a,ha,heq⟩:=positive_circle_representative hJnorm hn
  exact ⟨a,by simpa only [sub_neg_eq_add] using ha,heq.symm ▸ hJLD⟩

end IGBlueprint.Lib.N25_6
