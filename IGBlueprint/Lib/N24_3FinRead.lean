import IGBlueprint.Lib.N24_3FinVary
import IGBlueprint.Lib.N22_1FinCode
import IGBlueprint.Lib.N21_3Env

/-! # Node 24.3: the image ray is a measurable function of the ray

There are measurable maps agreeing with the image ray, the image clock, and its inverse on all rays
inside the level (`img_read`, `clk_read`, `back_read`). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N24_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin

/-- A ray-valued map whose coordinates are sequentially continuous along a set has a measurable
extension. -/
theorem exists_measurable_ray {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {Q : Set X} {φ : X → PlaneRay}
    (hg : ∀ x ∈ Q, φ x ∈ Good)
    (hφ : ∀ x ∈ Q, ∀ L : ℕ → X, (∀ n, L n ∈ Q) → Tendsto L atTop (𝓝 x) → ∀ u : ℝ,
      Tendsto (fun n => (φ (L n)).U u) atTop (𝓝 ((φ x).U u)) ∧ Tendsto (fun n => (φ (L n)).X u) atTop (𝓝 ((φ x).X u)) ∧
      Tendsto (fun n => (φ (L n)).η u) atTop (𝓝 ((φ x).η u))) :
    ∃ ψ : X → PlaneRay, Measurable ψ ∧ ∀ x ∈ Q, ψ x = φ x := by
  -- the values at the rational times
  let Z := (ℚ → ℝ) × (ℚ → ℝ) × (ℚ → ℂ)
  let ev : RayPath → Z := fun c => (fun q => c.1 q,fun q => c.2.1 q,fun q => c.2.2 q)
  have hev : Measurable ev := by
    refine Measurable.prodMk (measurable_pi_iff.2 fun q => ?_) (Measurable.prodMk (measurable_pi_iff.2 fun q => ?_) (measurable_pi_iff.2 fun q => ?_))
    · exact (ContinuousMap.measurable_eval (q:ℝ)).comp measurable_fst
    · exact (ContinuousMap.measurable_eval (q:ℝ)).comp (measurable_fst.comp measurable_snd)
    · exact (ContinuousMap.measurable_eval (q:ℝ)).comp (measurable_snd.comp measurable_snd)
  have hinj : Function.Injective ev := by
    rintro ⟨c1,c2,c3⟩ ⟨d1,d2,d3⟩ h
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    obtain ⟨h2,h3⟩ := Prod.mk.inj h2
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact DFunLike.coe_injective (Rat.isDenseEmbedding_coe_real.dense.equalizer c1.continuous d1.continuous (funext fun q => congrFun h1 q))
    · exact DFunLike.coe_injective (Rat.isDenseEmbedding_coe_real.dense.equalizer c2.continuous d2.continuous (funext fun q => congrFun h2 q))
    · exact DFunLike.coe_injective (Rat.isDenseEmbedding_coe_real.dense.equalizer c3.continuous d3.continuous (funext fun q => congrFun h3 q))
  obtain ⟨r,hr,hre⟩ := (hev.measurableEmbedding hinj).exists_measurable_extend (g := (id : RayPath → RayPath)) measurable_id
    fun _ => ⟨default⟩
  choose a ha hae using fun q : ℚ => N21_3.exists_measurable_eqOn_real (S := Q) (φ := fun x => (φ x).U q)
    fun x hx L hL hLt => (hφ x hx L hL hLt q).1
  choose b hb hbe using fun q : ℚ => N21_3.exists_measurable_eqOn_real (S := Q) (φ := fun x => (φ x).X q)
    fun x hx L hL hLt => (hφ x hx L hL hLt q).2.1
  choose d hd hde using fun q : ℚ => N21_3.exists_measurable_eqOn (S := Q) (φ := fun x => (φ x).η q)
    fun x hx L hL hLt => (hφ x hx L hL hLt q).2.2
  refine ⟨fun x => rayDecode (r (fun q => a q x,fun q => b q x,fun q => d q x)),measurable_rayDecode.comp (hr.comp
    ((measurable_pi_iff.2 ha).prodMk ((measurable_pi_iff.2 hb).prodMk (measurable_pi_iff.2 hd)))),fun x hx => ?_⟩
  have e : ((fun q => a q x,fun q => b q x,fun q => d q x) : Z) = ev (rayCode (φ x)) := by
    have h1 := rayDecode_rayCode (hg x hx)
    simp only [ev]
    have e1 : ∀ t, (rayCode (φ x)).1 t = (φ x).U t := fun t => congrFun (congrArg PlaneRay.U h1) t
    have e2 : ∀ t, (rayCode (φ x)).2.1 t = (φ x).X t := fun t => congrFun (congrArg PlaneRay.X h1) t
    have e3 : ∀ t, (rayCode (φ x)).2.2 t = (φ x).η t := fun t => congrFun (congrArg PlaneRay.η h1) t
    refine Prod.ext (funext fun q => ?_) (Prod.ext (funext fun q => ?_) (funext fun q => ?_))
    · exact (hae q x hx).trans (e1 q).symm
    · exact (hbe q x hx).trans (e2 q).symm
    · exact (hde q x hx).trans (e3 q).symm
  show rayDecode (r _) = _
  rw [e,show r (ev _) = _ from congrFun hre _]
  exact rayDecode_rayCode (hg x hx)

theorem rconv_of {c : ℕ → RayPath} {c₀ : RayPath} (h : Tendsto c atTop (𝓝 c₀)) : RConv (fun n => rayDecode (c n)) (rayDecode c₀) := by
  have h1 := (continuous_fst.tendsto c₀).comp h
  have h2 := ((continuous_fst.comp continuous_snd).tendsto c₀).comp h
  have h3 := ((continuous_snd.comp continuous_snd).tendsto c₀).comp h
  exact ⟨ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 h1,ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 h2,
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 h3,c₀.1.continuous,c₀.2.1.continuous,c₀.2.2.continuous⟩

variable {U V : Set ℂ} {f g : ℂ → ℂ} {a : ℂ → ℝ} {C O : Set ℂ} {h : ℝ} {C' O' : Set ℂ} {h' : ℝ}
  (S : Setup U V f g a C O h C' O' h')
include S

theorem img_good {e : PlaneRay} {T : ℝ} (m : Emb f C C' e T) (he : e ∈ Good) : imgRay f a h e T ∈ Good := by
  have hb := back_cont S m
  have hl := back_le S m
  have h1 := (ell_path_cont S m (x := fun s => -e.U s) he.1.neg.continuousOn).comp_continuous hb hl
  have h2 := (ell_path_cont S m (x := fun s => -e.V s) (he.1.add he.2.2).neg.continuousOn).comp_continuous hb hl
  exact ⟨h1.neg,S.c.fd.continuousOn.comp_continuous (he.2.1.comp hb) fun r =>
    S.cl.KU (m.sC (hl r)) (mem_insert_of_mem _ ⟨_,self_mem_Iic,rfl⟩),h1.sub h2⟩

theorem img_read : ∃ I : PlaneRay × ℝ → PlaneRay, Measurable I ∧ ∀ e T, e ∈ Good → Emb f C C' e T → I (e,T) = imgRay f a h e T := by
  let _ : MetricSpace (RayPath × ℝ) := TopologicalSpace.metrizableSpaceMetric _
  obtain ⟨ψ,hψ,h1⟩ := exists_measurable_ray (X := RayPath × ℝ) (Q := {x | Emb f C C' (rayDecode x.1) x.2})
    (φ := fun x => imgRay f a h (rayDecode x.1) x.2) (fun x hx => img_good S hx (rayDecode_good _)) (fun x hx L hL hLt u => by
      have k1 := rconv_of ((continuous_fst.tendsto x).comp hLt)
      exact img_vary S k1 hL hx ((continuous_snd.tendsto x).comp hLt) tendsto_const_nhds)
  refine ⟨fun y => ψ (rayCode y.1,y.2),hψ.comp ((measurable_rayCode.comp measurable_fst).prodMk measurable_snd),fun e T he m => ?_⟩
  have h2 := h1 (rayCode e,T) (by show Emb f C C' (rayDecode (rayCode e)) T; rw [rayDecode_rayCode he]; exact m)
  show ψ (rayCode e,T) = _
  rw [h2,rayDecode_rayCode he]

theorem clk_read : ∃ k : PlaneRay × ℝ → ℝ, Measurable k ∧ ∀ e T, e ∈ Good → Emb f C C' e T → k (e,T) = clk f e T := by
  let _ : MetricSpace (RayPath × ℝ) := TopologicalSpace.metrizableSpaceMetric _
  obtain ⟨ψ,hψ,h1⟩ := N21_3.exists_measurable_eqOn_real (X := RayPath × ℝ) (S := {x | Emb f C C' (rayDecode x.1) x.2})
    (φ := fun x => clk f (rayDecode x.1) x.2) (fun x hx L hL hLt =>
      clk_vary S (rconv_of ((continuous_fst.tendsto x).comp hLt)) hL hx (fun _ => le_rfl) le_rfl ((continuous_snd.tendsto x).comp hLt))
  refine ⟨fun y => ψ (rayCode y.1,y.2),hψ.comp ((measurable_rayCode.comp measurable_fst).prodMk measurable_snd),fun e T he m => ?_⟩
  have h2 := h1 (rayCode e,T) (by show Emb f C C' (rayDecode (rayCode e)) T; rw [rayDecode_rayCode he]; exact m)
  show ψ (rayCode e,T) = _
  rw [h2,rayDecode_rayCode he]

theorem back_read : ∃ b : PlaneRay × ℝ × ℝ → ℝ, Measurable b ∧ ∀ e T u, e ∈ Good → Emb f C C' e T → b (e,T,u) = back f e T u := by
  let _ : MetricSpace (RayPath × ℝ × ℝ) := TopologicalSpace.metrizableSpaceMetric _
  obtain ⟨ψ,hψ,h1⟩ := N21_3.exists_measurable_eqOn_real (X := RayPath × ℝ × ℝ) (S := {x | Emb f C C' (rayDecode x.1) x.2.1})
    (φ := fun x => back f (rayDecode x.1) x.2.1 x.2.2) (fun x hx L hL hLt =>
      back_vary S (rconv_of ((continuous_fst.tendsto x).comp hLt)) hL hx (((continuous_fst.comp continuous_snd).tendsto x).comp hLt)
        (((continuous_snd.comp continuous_snd).tendsto x).comp hLt))
  refine ⟨fun y => ψ (rayCode y.1,y.2),hψ.comp ((measurable_rayCode.comp measurable_fst).prodMk measurable_snd),fun e T u he m => ?_⟩
  have h2 := h1 (rayCode e,T,u) (by show Emb f C C' (rayDecode (rayCode e)) T; rw [rayDecode_rayCode he]; exact m)
  show ψ (rayCode e,T,u) = _
  rw [h2,rayDecode_rayCode he]

end IGBlueprint.Lib.N24_3Fin
