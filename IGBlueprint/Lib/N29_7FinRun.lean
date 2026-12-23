import IGBlueprint.Lib.N29_7FinSec
import IGBlueprint.Lib.N3_2FullBranch
import IGBlueprint.Lib.N27_4FinClock

/-! The traversal of a lens by the middle line, in the half plane. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_7Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin

local notation "𝕀" => Icc (0 : ℝ) 1

/-- A change of clock of the unit interval. -/
structure Clock (ψ : ℝ → ℝ) : Prop where
  mono : StrictMonoOn ψ 𝕀
  cont : ContinuousOn ψ 𝕀
  zero : ψ 0 = 0
  one : ψ 1 = 1

theorem Clock.maps {ψ : ℝ → ℝ} (h : Clock ψ) : MapsTo ψ 𝕀 𝕀 := fun u hu => by
  constructor
  · rw [← h.zero]; exact h.mono.monotoneOn ⟨le_rfl, zero_le_one⟩ hu hu.1
  · rw [← h.one]; exact h.mono.monotoneOn hu ⟨zero_le_one, le_rfl⟩ hu.2

theorem Clock.maps' {ψ : ℝ → ℝ} (h : Clock ψ) : MapsTo ψ (Ioo 0 1) (Ioo 0 1) := fun u hu => by
  constructor
  · rw [← h.zero]; exact h.mono ⟨le_rfl, zero_le_one⟩ (Ioo_subset_Icc_self hu) hu.1
  · rw [← h.one]; exact h.mono (Ioo_subset_Icc_self hu) ⟨zero_le_one, le_rfl⟩ hu.2

/-- **The canonical run of an injective path is the path on another clock.** -/
theorem run_ofFun {f : ℝ → Sph} (hf : ContinuousOn f 𝕀) (hi : InjOn f 𝕀) :
    ∃ ψ, Clock ψ ∧ ∀ u ∈ 𝕀, (Curve.ofFun f).run u = f (ψ u) := by
  let p : RawCurve := ⟨fun u => f u, hf.comp_continuous continuous_subtype_val Subtype.prop⟩
  have hpi : Function.Injective p := fun u v h => Subtype.ext (hi u.2 v.2 h)
  obtain ⟨φ, h⟩ := par_ofRaw hpi
  have he : Curve.ofFun f = Curve.ofRaw p := N1_2.ofFun_eq_ofRaw fun u => rfl
  choose! ψ hψ1 hψ2 using h.surj
  have hmono : StrictMonoOn ψ 𝕀 := fun u hu v hv huv => by
    by_contra hn
    have := h.mono.monotoneOn (hψ1 v hv) (hψ1 u hu) (not_lt.1 hn)
    rw [hψ2 u hu, hψ2 v hv] at this
    linarith
  have hback : ∀ t ∈ 𝕀, ψ (φ t) = t := fun t ht => h.mono.injOn (hψ1 _ (h.mem t ht)) ht (hψ2 _ (h.mem t ht))
  refine ⟨ψ, ⟨hmono, ?_, ?_, ?_⟩, fun u hu => ?_⟩
  · let g : 𝕀 → 𝕀 := fun u => ⟨ψ u, hψ1 u u.2⟩
    have hg : StrictMono g := fun u v huv => hmono u.2 v.2 huv
    have hgs : Function.Surjective g := fun t => ⟨⟨φ t, h.mem t t.2⟩, Subtype.ext (hback t t.2)⟩
    have hgc : Continuous g := (hg.orderIsoOfSurjective g hgs).continuous
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_subtype_val.comp hgc
  · have := hback 0 ⟨le_rfl, zero_le_one⟩
    rwa [h.zero] at this
  · have := hback 1 ⟨zero_le_one, le_rfl⟩
    rwa [h.one] at this
  · rw [he, ← hψ2 u hu, h.run _ (hψ1 u hu), hψ2 u hu, projIcc_of_mem _ (hψ1 u hu)]
    rfl

/-- The run of the traversal in the half plane. -/
structure Trav (l : Lens) (b : Passage) (t₀ t₁ : ℝ) (χ : ℝ → ℝ) (ρ : ℝ → ℂ) : Prop where
  mono : StrictMonoOn χ 𝕀
  cont : ContinuousOn χ 𝕀
  zero : χ 0 = t₀
  one : χ 1 = t₁
  path : ContinuousOn ρ (Ico 0 1)
  start : ρ 0 = 0
  far : Tendsto (fun u => ‖ρ u‖) (𝓝[<] 1) atTop
  mem : ∀ u ∈ Ioo (0 : ℝ) 1, ρ u ∈ closure H \ {0}
  lift : ∀ u ∈ Ioo (0 : ℝ) 1, l.liftMap (ρ u) = b.pos (lt (χ u))

theorem exists_trav {l : Lens} {b : Passage} (hv : l.valid) (hb : ProperLine b.pos) {t₀ t₁ : ℝ}
    (ht₀ : t₀ ∈ 𝕀) (ht₁ : t₁ ∈ 𝕀) (ht : t₀ < t₁) (hen : l.entry = pt (lineArc b.pos t₀))
    (hex : l.exit = pt (lineArc b.pos t₁)) (hin : ∀ t ∈ Icc t₀ t₁, pt (lineArc b.pos t) ∈ closure l.room) :
    ∃ χ, Trav l b t₀ t₁ χ (value ∘ (l.traversal b.packedLine).run) := by
  obtain ⟨-, -, hcc, hbij, -⟩ := hv
  have hsub : Icc t₀ t₁ ⊆ 𝕀 := Icc_subset_Icc ht₀.1 ht₁.2
  -- the piece of the packed line
  obtain ⟨φ, h⟩ := packed_par hb
  have e : ∀ {s : ℝ}, s ∈ 𝕀 → b.packedLine.firstTime {pt (lineArc b.pos s)} = φ s :=
    fun {s} hs => by rw [← h.run s hs]; exact firstTime_run h.simple (h.mem s hs)
  have hφ := h.mono ht₀ ht₁ ht
  -- the run of the packed line
  have hpc : ContinuousOn (fun t => pt (lineArc b.pos t)) 𝕀 :=
    OnePoint.continuous_coe.comp_continuousOn (lineArc_continuousOn hb)
  have hpi : InjOn (fun t => pt (lineArc b.pos t)) 𝕀 := fun s hs t ht he =>
    lineArc_injOn hb hs ht (OnePoint.coe_injective he)
  have hpe : b.packedLine = Curve.ofFun fun t => pt (lineArc b.pos t) := by
    unfold Passage.packedLine
    congr 1
    funext t
    unfold lineArc
    split_ifs <;> rfl
  obtain ⟨ψ, hψ, hψr⟩ := run_ofFun hpc hpi
  rw [← hpe] at hψr
  have hφψ : ∀ s ∈ 𝕀, ψ (φ s) = s := fun s hs => by
    have h1 := hψr (φ s) (h.mem s hs)
    rw [h.run s hs] at h1
    exact (hpi hs (hψ.maps (h.mem s hs)) h1).symm
  -- the clock of the piece
  set A : ℝ → ℝ := fun x => φ t₀ + (φ t₁ - φ t₀) * x with hA
  have hAc : Continuous A := by simp only [hA]; exact continuous_const.add (continuous_const.mul continuous_id)
  have hAm : StrictMono A := fun x y hxy => by simp only [hA]; nlinarith
  have hAI : MapsTo A 𝕀 𝕀 := fun x hx => by
    constructor
    · refine (h.mem t₀ ht₀).1.trans ?_; simp only [hA]; nlinarith [hx.1]
    · refine le_trans ?_ (h.mem t₁ ht₁).2; simp only [hA]; nlinarith [hx.2]
  set η : ℝ → ℝ := fun x => ψ (A x) with hη
  have hηm : StrictMonoOn η 𝕀 := fun x hx y hy hxy => hψ.mono (hAI hx) (hAI hy) (hAm hxy)
  have hηc : ContinuousOn η 𝕀 := hψ.cont.comp (hAc.continuousOn) hAI
  have hη0 : η 0 = t₀ := by simp only [hη, hA, mul_zero, add_zero]; exact hφψ t₀ ht₀
  have hη1 : η 1 = t₁ := by simp only [hη, hA, mul_one, add_sub_cancel]; exact hφψ t₁ ht₁
  have hηI : MapsTo η 𝕀 (Icc t₀ t₁) := fun x hx =>
    ⟨hη0 ▸ hηm.monotoneOn ⟨le_rfl, zero_le_one⟩ hx hx.1, hη1 ▸ hηm.monotoneOn hx ⟨zero_le_one, le_rfl⟩ hx.2⟩
  have hbt : b.packedLine.between l.entry l.exit = Curve.ofFun fun x => pt (lineArc b.pos (η x)) := by
    rw [hen, hex]
    unfold Curve.between
    rw [e ht₀, e ht₁]
    exact N1_2.ofFun_congr fun x hx => hψr (A x) (hAI hx)
  obtain ⟨ψ₁, hψ₁, hr₁⟩ := run_ofFun (f := fun x => pt (lineArc b.pos (η x)))
    (hpc.comp hηc fun x hx => hsub (hηI hx)) (fun x hx y hy he => hηm.injOn hx hy (hpi (hsub (hηI hx)) (hsub (hηI hy)) he))
  rw [← hbt] at hr₁
  -- the image under the inverse chart
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have himg : l.chart '' closure half = closure l.room := hbij.image_eq
  have hinv := N14_1.continuousOn_inverseOn hK hcc hbij.injOn
  rw [himg] at hinv
  have hspec : ∀ {y}, y ∈ closure l.room → InverseOn l.chart (closure half) y ∈ closure half ∧
      l.chart (InverseOn l.chart (closure half) y) = y := fun hy => N14_1.inverseOn_spec (himg.symm ▸ hy)
  set θ : ℝ → ℝ := fun x => η (ψ₁ x) with hθ
  have hθm : StrictMonoOn θ 𝕀 := fun x hx y hy hxy => hηm (hψ₁.maps hx) (hψ₁.maps hy) (hψ₁.mono hx hy hxy)
  have hθc : ContinuousOn θ 𝕀 := hηc.comp hψ₁.cont hψ₁.maps
  have hθI : MapsTo θ 𝕀 (Icc t₀ t₁) := fun x hx => hηI (hψ₁.maps hx)
  set G : ℝ → Sph := fun x => InverseOn l.chart (closure half) (pt (lineArc b.pos (θ x))) with hG
  have hroom : ∀ x ∈ 𝕀, pt (lineArc b.pos (θ x)) ∈ closure l.room := fun x hx => hin _ (hθI hx)
  have hGc : ContinuousOn G 𝕀 := hinv.comp (hpc.comp hθc fun x hx => hsub (hθI hx)) hroom
  have hGi : InjOn G 𝕀 := fun x hx y hy he => by
    have h1 := (hspec (hroom x hx)).2
    have h2 := (hspec (hroom y hy)).2
    have h3 : pt (lineArc b.pos (θ x)) = pt (lineArc b.pos (θ y)) := by
      rw [← h1, ← h2]; exact congrArg _ he
    exact hθm.injOn hx hy (hpi (hsub (hθI hx)) (hsub (hθI hy)) h3)
  have htr : l.traversal b.packedLine = Curve.ofFun G := by
    unfold Lens.traversal Curve.map
    exact N1_2.ofFun_congr fun x hx => by simp only [Function.comp_apply, hG]; rw [hr₁ x hx]
  obtain ⟨ψ₂, hψ₂, hr₂⟩ := run_ofFun hGc hGi
  rw [← htr] at hr₂
  set χ : ℝ → ℝ := fun x => θ (ψ₂ x) with hχ
  have hχm : StrictMonoOn χ 𝕀 := fun x hx y hy hxy => hθm (hψ₂.maps hx) (hψ₂.maps hy) (hψ₂.mono hx hy hxy)
  have hχ0 : χ 0 = t₀ := by simp only [hχ, hθ]; rw [hψ₂.zero, hψ₁.zero, hη0]
  have hχ1 : χ 1 = t₁ := by simp only [hχ, hθ]; rw [hψ₂.one, hψ₁.one, hη1]
  have hrun : ∀ u ∈ 𝕀, (l.traversal b.packedLine).run u ∈ closure half ∧
      l.chart ((l.traversal b.packedLine).run u) = pt (lineArc b.pos (χ u)) := fun u hu => by
    rw [hr₂ u hu]; exact hspec (hroom _ (hψ₂.maps hu))
  have hrc : ContinuousOn (l.traversal b.packedLine).run 𝕀 := N1_2.continuousOn_run _
  have hz0 : pt 0 ∈ closure half := N4_5.pt_mem_closure_half (by simp)
  have m0 : (0 : ℝ) ∈ 𝕀 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ 𝕀 := ⟨zero_le_one, le_rfl⟩
  have hs0 : (l.traversal b.packedLine).run 0 = pt 0 :=
    hbij.injOn (hrun 0 m0).1 hz0 (by rw [(hrun 0 m0).2, hχ0, ← hen]; rfl)
  have hs1 : (l.traversal b.packedLine).run 1 = pole :=
    hbij.injOn (hrun 1 m1).1 N4_5.pole_mem_closure_half (by rw [(hrun 1 m1).2, hχ1, ← hex]; rfl)
  have hχI : ∀ {u}, u ∈ 𝕀 → χ u ∈ 𝕀 := fun hu => hsub (hθI (hψ₂.maps hu))
  have hnp : ∀ u ∈ Ico (0 : ℝ) 1, (l.traversal b.packedLine).run u ≠ pole := fun u hu he => by
    have h1 := (hrun u (Ico_subset_Icc_self hu)).2
    rw [he, show l.chart pole = l.exit from rfl, hex, ← hχ1] at h1
    exact hu.2.ne (hχm.injOn (Ico_subset_Icc_self hu) m1 (hpi (hχI (Ico_subset_Icc_self hu)) (hχI m1) h1.symm))
  have hval : ∀ u ∈ Ico (0 : ℝ) 1, pt (value ((l.traversal b.packedLine).run u)) = (l.traversal b.packedLine).run u := by
    intro u hu
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hnp u hu)
    rw [← hw]; rfl
  refine ⟨χ, hχm, hθc.comp hψ₂.cont hψ₂.maps, hχ0, hχ1, fun u hu => ?_, ?_, ?_, fun u hu => ?_, fun u hu => ?_⟩
  · obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hnp u hu)
    have h1 : ContinuousAt value ((l.traversal b.packedLine).run u) := by
      rw [← hw]; exact N1_1.continuousAt_value w
    exact h1.comp_continuousWithinAt ((hrc u (Ico_subset_Icc_self hu)).mono Ico_subset_Icc_self)
  · show value _ = 0
    rw [hs0]; rfl
  · -- the far end
    have h1 : Tendsto (l.traversal b.packedLine).run (𝓝[<] 1) (𝓝 pole) := by
      rw [← hs1]
      refine (hrc 1 m1).mono_left ?_
      rw [← nhdsWithin_Ioo_eq_nhdsLT (zero_lt_one (α := ℝ))]
      exact nhdsWithin_mono _ Ioo_subset_Icc_self
    have h2 : Tendsto (fun u => pt (value ((l.traversal b.packedLine).run u))) (𝓝[<] 1) (𝓝 pole) := by
      refine h1.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with u hu
      exact (hval u ⟨hu.1.le, hu.2⟩).symm
    rw [Filter.tendsto_atTop]
    intro R
    have h3 : (pt '' closedBall (0 : ℂ) R)ᶜ ∈ 𝓝 pole :=
      ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.isOpen_compl.mem_nhds
        fun ⟨w, _, he⟩ => OnePoint.coe_ne_infty w he
    filter_upwards [h2.eventually h3] with u hu
    by_contra hn
    exact hu ⟨_, mem_closedBall_zero_iff.2 (not_le.1 hn).le, rfl⟩
  · have huI := Ioo_subset_Icc_self hu
    have h1 := (hrun u huI).1
    rw [← hval u ⟨hu.1.le, hu.2⟩] at h1
    refine ⟨mem_clH.2 (N1_1.mem_closure_half h1), fun h0 => ?_⟩
    have h2 : (l.traversal b.packedLine).run u = pt 0 := by
      rw [← hval u ⟨hu.1.le, hu.2⟩]; exact congrArg pt h0
    have h3 := (hrun u huI).2
    rw [h2, show l.chart (pt 0) = l.entry from rfl, hen, ← hχ0] at h3
    exact hu.1.ne (hχm.injOn m0 huI (hpi (hχI m0) (hχI huI) h3))
  · have huI := Ioo_subset_Icc_self hu
    have h1 := (hrun u huI).2
    have h2 : χ u ∈ Ioo (0 : ℝ) 1 :=
      ⟨ht₀.1.trans_lt (hχ0 ▸ hχm m0 huI hu.1), (hχ1 ▸ hχm huI m1 hu.2).trans_le ht₁.2⟩
    rw [← hval u ⟨hu.1.le, hu.2⟩, lineArc_mid h2] at h1
    show unpack (l.chart (pt (value ((l.traversal b.packedLine).run u)))) = _
    rw [h1, unpack_pk]

end IGBlueprint.Lib.N29_7Fin
