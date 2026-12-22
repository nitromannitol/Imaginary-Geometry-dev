import IGBlueprint.Lib.N30_2FinCircular
import IGBlueprint.Lib.N30_2FinCollar
import IGBlueprint.Lib.N30_1Chart
import IGBlueprint.Lib.N4_1CorrA
import IGBlueprint.S26Reflection

/-! From the finite list of exceptional accesses to vanishing at the whole observed set, one
component at a time (Lib for node 30.2). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function

namespace IGBlueprint.Lib.N30_2Fin

/-- Vanishing at the collars of the arcs of the curves `c`. -/
def ArcVanish {m : ℕ} (c : Fin m → Curve) (B : Set ℂ) (Q : ℂ → ℝ) : Prop :=
  ∀ i, ∀ (F : ℂ ≃ₜ ℂ) (s t : ℝ), 0 ≤ s → s < t → t ≤ 1 →
    F '' (Complex.ofReal '' Ioo (-1) 1) = pt ⁻¹' ((c i).part s t).openTrace →
    F '' (IGBlueprint.H ∩ D) ⊆ B → Tendsto Q (𝓝[F '' (IGBlueprint.H ∩ D)] (F 0)) (𝓝 0)

/-- Logarithmic bounds in the charts whose images stay in `L`. -/
def LogCharts (B L : Set ℂ) (Q : ℂ → ℝ) : Prop :=
  ∀ g r, bankChart B r g → MapsTo g (halfDisk r) L → chartBound (Q ∘ g) r

theorem frontier_component {V K A : Set ℂ} (hV : IsOpen V) (hK : IsClosed K) (hA : IsComp (V \ K) A)
    {y : ℂ} (hy : y ∈ frontier A) : y ∈ K ∨ y ∈ frontier V := by
  obtain ⟨z, hz, rfl⟩ := hA
  have hW : IsOpen (V \ K) := hV.sdiff hK
  rw [frontier, hW.connectedComponentIn.interior_eq] at hy
  by_contra hcon
  push Not at hcon
  have hyV : y ∈ V := by
    by_contra h
    refine hcon.2 ⟨closure_mono ((connectedComponentIn_subset _ _).trans sdiff_subset) hy.1, ?_⟩
    rwa [hV.interior_eq]
  have hyW : y ∈ V \ K := ⟨hyV, hcon.1⟩
  obtain ⟨w, hwy, hwA⟩ := mem_closure_iff_nhds.1 hy.1 _
    (hW.connectedComponentIn.mem_nhds (mem_connectedComponentIn hyW))
  refine hy.2 ?_
  rw [connectedComponentIn_eq hwA, ← connectedComponentIn_eq hwy]
  exact mem_connectedComponentIn hyW

section One

variable {U V : Window} {K : Set ℂ} {Q : ℂ → ℝ} {m : ℕ} {c : Fin m → Curve} {A O : Set ℂ} {f : ℂ → ℂ}

/-- The limit at one boundary point of the circular model. -/
theorem tendsto_at_access (hK : IsCompact K) (hKV : K ⊆ points V) (hVU : closure (points V) ⊆ points U)
    (hQ : Harmonic (points U \ K) Q) (hlog : LogCharts (points U \ K) (closure (points V)) Q)
    (hA : IsComp (points V \ K) A) (hbank : ArcVanish c (points U \ K) Q)
    (hO : circularDomain O) (hOo : IsOpen O) (hfc : ContinuousOn f (closure O)) (hfb : BijOn f O A)
    (hfd : DifferentiableOn ℂ f O) (hffr : MapsTo f (frontier O) (frontier A))
    (hfin : {x ∈ frontier O | f x ∉ frontier (points V) ∧ ¬∃ i, oneSidedAccess (c i) A O f x}.Finite)
    {x : ℂ} (hx : x ∈ frontier O) (hfx : f x ∈ K) : Tendsto (fun z => Q (f z)) (𝓝[O] x) (𝓝 0) := by
  have hAV : A ⊆ points V \ K := by obtain ⟨z, -, rfl⟩ := hA; exact connectedComponentIn_subset _ _
  have hAU : A ⊆ points U \ K := hAV.trans (sdiff_subset_sdiff_left (subset_closure.trans hVU))
  have hUKo : IsOpen (points U \ K) := U.isOpen.sdiff hK.isClosed
  set X := {x ∈ frontier O | f x ∉ frontier (points V) ∧ ¬∃ i, oneSidedAccess (c i) A O f x} with hX
  have hclf : IsClosed (frontier (points V)) := isClosed_frontier
  have hfxV : f x ∉ frontier (points V) := fun h => by
    exact h.2 ((IsOpen.interior_eq (s := points V) V.isOpen).symm ▸ hKV hfx)
  -- the regular boundary points
  have hreg : ∀ y ∈ frontier O, y ∉ X → f y ∉ frontier (points V) → Tendsto (fun z => Q (f z)) (𝓝[O] y) (𝓝 0) := by
    intro y hy hyX hyV
    have hac : ∃ i, oneSidedAccess (c i) A O f y := by
      by_contra h; exact hyX ⟨hy, hyV, h⟩
    obtain ⟨i, F, s, t, h1, h2, h3, -, h5, h6, h7, h8⟩ := hac
    have hT := hbank i F s t h1 h2 h3 h6 (h7.trans hAU)
    rw [h5] at hT
    refine hT.comp (tendsto_nhdsWithin_iff.2 ⟨?_, h8⟩)
    exact (hfc y (frontier_subset_closure hy)).tendsto.mono_left (nhdsWithin_mono _ subset_closure)
  obtain ⟨S⟩ := exists_straight hO hx
  have hGc : ContinuousOn S.G (ball 0 S.r) := S.diff.continuousOn
  have h0 : (0:ℂ) ∈ ball (0:ℂ) S.r := mem_ball_self S.pos
  have hG0 : ContinuousAt S.G 0 := hGc.continuousAt (isOpen_ball.mem_nhds h0)
  -- real points are boundary points
  have hreal : ∀ t : ℝ, (t:ℂ) ∈ ball (0:ℂ) S.r → S.G t ∈ frontier O := by
    intro t ht
    have h1 : S.G t ∉ O := fun h => by have := (S.side _ ht).1 h; simp at this
    refine ⟨?_, by rwa [hOo.interior_eq]⟩
    have hT : Tendsto S.G (𝓝[IGBlueprint.H] (t:ℂ)) (𝓝 (S.G t)) :=
      (hGc.continuousAt (isOpen_ball.mem_nhds ht)).tendsto.mono_left nhdsWithin_le_nhds
    have hnb : NeBot (𝓝[IGBlueprint.H] (t:ℂ)) := by
      rw [← mem_closure_iff_nhdsWithin_neBot, show closure (IGBlueprint.H : Set ℂ) = {z | 0 ≤ z.im} from
        Complex.closure_setOfPred_lt_im 0]
      simp
    refine mem_closure_of_tendsto hT ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds ht)] with w hw hwb
    exact (S.side w hwb).2 hw
  -- a scale without other exceptional points
  have hXc : IsClosed (X \ {x}) := (hfin.subset sdiff_subset).isClosed
  have hev1 : ∀ᶠ w in 𝓝 (0:ℂ), S.G w ∉ X \ {x} := by
    have := hG0.tendsto
    rw [S.zero] at this
    exact this.eventually (hXc.isOpen_compl.mem_nhds fun h => h.2 rfl)
  have hev2 : ∀ᶠ w in 𝓝 (0:ℂ), S.G w ∈ closure O → f (S.G w) ∉ frontier (points V) := by
    have h1 : Tendsto f (𝓝[closure O] x) (𝓝 (f x)) := (hfc x (frontier_subset_closure hx)).tendsto
    have h2 := eventually_nhdsWithin_iff.1 (h1.eventually (hclf.isOpen_compl.mem_nhds hfxV))
    have := hG0.tendsto
    rw [S.zero] at this
    exact this.eventually h2
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((hev1.and hev2).and (isOpen_ball.mem_nhds h0))
  have hsub : ball (0:ℂ) ρ ⊆ ball 0 S.r := fun w hw => (hb w hw).2
  have hmapO : MapsTo S.G (halfDisk ρ) O := fun w hw => (S.side w (hsub hw.2)).2 hw.1
  let φ : ℂ → ℝ := Q ∘ (f ∘ S.G)
  have hfGd : DifferentiableOn ℂ (f ∘ S.G) (halfDisk ρ) := hfd.comp (S.diff.mono (inter_subset_right.trans hsub)) hmapO
  have hmapA : MapsTo (f ∘ S.G) (halfDisk ρ) A := hfb.mapsTo.comp hmapO
  have hφ : Harmonic (halfDisk ρ) φ := fun w hw =>
    Lib.N4_1.harmonicAt_comp (hQ _ (hAU (hmapA hw))) (hfGd.analyticAt ((isOpen_halfDisk ρ).mem_nhds hw))
  have htb : ∀ t ∈ Ioo (-ρ) ρ, (t:ℂ) ∈ ball (0:ℂ) ρ := fun t ht => by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.2 ht
  have hK' : ∀ t ∈ Ioo (-ρ) ρ, f (S.G t) ∈ K := fun t ht => by
    have h1 := hreal t (hsub (htb t ht))
    exact (frontier_component V.isOpen hK.isClosed hA (hffr h1)).resolve_right
      ((hb _ (htb t ht)).1.2 (frontier_subset_closure h1))
  have hGt : ∀ t ∈ Ioo (-ρ) ρ, Tendsto S.G (𝓝[halfDisk ρ] (t:ℂ)) (𝓝[O] (S.G t)) := fun t ht =>
    tendsto_nhdsWithin_iff.2 ⟨(hGc.continuousAt (isOpen_ball.mem_nhds (hsub (htb t ht)))).tendsto.mono_left
      nhdsWithin_le_nhds, by filter_upwards [self_mem_nhdsWithin] with w hw using hmapO hw⟩
  have hchart : bankChart (points U \ K) ρ (f ∘ S.G) := by
    refine ⟨hρ, hfGd, hfb.injOn.comp (S.inj.mono (inter_subset_right.trans hsub)) hmapO, hmapA.mono_right hAU,
      fun t ht L hL hLc => ?_⟩
    have h1 : Tendsto (f ∘ S.G) (𝓝[halfDisk ρ] (t:ℂ)) (𝓝 (f (S.G t))) :=
      ((hfc _ (frontier_subset_closure (hreal t (hsub (htb t ht))))).tendsto.mono_left
        (nhdsWithin_mono _ subset_closure)).comp (hGt t ht)
    exact h1.eventually (hLc.isClosed.isOpen_compl.mem_nhds fun h => (hL h).2 (hK' t ht))
  have hcb : chartBound φ ρ := hlog _ _ hchart fun w hw => subset_closure (hAV (hmapA hw)).1
  have hlim := (n26_2.2 ρ hρ φ hφ hcb 0 ⟨by linarith, hρ⟩ fun t ht ht0 => by
    have h1 := hreal t (hsub (htb t ht))
    have h2 : S.G t ∉ X := fun h => (hb _ (htb t ht)).1.1 ⟨h, fun he => ht0 (by
      have : S.G t = S.G 0 := by rw [S.zero]; exact he
      exact_mod_cast S.inj (hsub (htb t ht)) h0 this)⟩
    have h3 := (hreg _ h1 h2 ((hb _ (htb t ht)).1.2 (frontier_subset_closure h1))).comp (hGt t ht)
    refine h3.mono_left ?_
    exact nhdsWithin_le_iff.2 (halfDisk_mem_nhdsWithin ht)).1
  -- return to the circular domain
  have hE : Tendsto S.E (𝓝[O] x) (𝓝[IGBlueprint.H] ((0:ℝ):ℂ)) := by
    have h1 : Tendsto S.E (𝓝 x) (𝓝 0) := by have := S.contE.tendsto; rwa [S.zeroE] at this
    rw [Complex.ofReal_zero]
    refine tendsto_nhdsWithin_iff.2 ⟨h1.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds S.back,
      mem_nhdsWithin_of_mem_nhds (h1.eventually (isOpen_ball.mem_nhds h0))] with y hy hy2 hy3
    exact (S.side _ hy3).1 (by rw [hy2]; exact hy)
  refine (hlim.comp hE).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds S.back] with y hy
  change Q (f (S.G (S.E y))) = _
  rw [hy]

end One

/-- **Vanishing at the observed set in one component.** -/
theorem near_component {U V : Window} {K : Set ℂ} {Q : ℂ → ℝ} {m : ℕ} {c : Fin m → Curve} {A : Set ℂ}
    (hK : IsCompact K) (hKV : K ⊆ points V) (hVU : insideCompactly V U)
    (hQ : Harmonic (points U \ K) Q) (hlog : LogCharts (points U \ K) (closure (points V)) Q)
    (hA : IsComp (points V \ K) A) (hbank : ArcVanish c (points U \ K) Q) (hfin : finiteExceptions c V A)
    {a : ℝ} (ha : 0 < a) : ∃ O, IsOpen O ∧ K ⊆ O ∧ ∀ z ∈ A ∩ O, |Q z| ≤ a := by
  obtain ⟨O, F, hO, hF, hX⟩ := hfin
  have hAV : A ⊆ points V \ K := by obtain ⟨z, -, rfl⟩ := hA; exact connectedComponentIn_subset _ _
  have hAo : IsOpen A := by
    obtain ⟨z, -, rfl⟩ := hA; exact (V.isOpen.sdiff hK.isClosed).connectedComponentIn
  have hclA : IsCompact (closure A) := hVU.1.of_isClosed_subset isClosed_closure
    (closure_mono (hAV.trans sdiff_subset))
  have hOo : IsOpen O := by
    obtain ⟨l, b, s, -, -, rfl⟩ := hO
    exact isOpen_ball.sdiff (isClosed_iUnion_of_finite fun _ => isClosed_closedBall)
  have hOb : IsCompact (closure O) := by
    obtain ⟨l, b, s, -, -, rfl⟩ := hO
    exact (isCompact_closedBall (0:ℂ) 1).of_isClosed_subset isClosed_closure
      (closure_minimal (sdiff_subset.trans ball_subset_closedBall) isClosed_closedBall)
  obtain ⟨-, hfc, hfb, hfd⟩ := N30_1Chart.coordinate_data hF hclA
  have hffr := N30_1Chart.mapsTo_frontier hF hOo hAo hclA
  by_contra hcon
  push Not at hcon
  have hseq : ∀ n : ℕ, ∃ z ∈ A, z ∈ thickening (1/((n:ℝ)+1)) K ∧ a < |Q z| := fun n => by
    obtain ⟨z, hz, hq⟩ := hcon (thickening (1/((n:ℝ)+1)) K) isOpen_thickening (self_subset_thickening (by positivity) K)
    exact ⟨z, hz.1, hz.2, hq⟩
  choose z hzA hzK hzQ using hseq
  choose w hw hwz using fun n => hfb.surjOn (hzA n)
  obtain ⟨x, hx, φ, hφ, hφx⟩ := hOb.tendsto_subseq fun n => subset_closure (hw n)
  have hwx : Tendsto (w ∘ φ) atTop (𝓝[O] x) := tendsto_nhdsWithin_iff.2 ⟨hφx, Eventually.of_forall fun n => hw _⟩
  have hfx : Tendsto (fun n => z (φ n)) atTop (𝓝 (localCoord F x)) := by
    have := ((hfc x hx).tendsto.mono_left (nhdsWithin_mono _ subset_closure)).comp hwx
    refine this.congr fun n => ?_
    simp only [Function.comp, hwz]
  have hKne : K.Nonempty := by
    obtain ⟨y, hy, -⟩ := mem_thickening_iff.1 (hzK 0)
    exact ⟨y, hy⟩
  have hfxK : localCoord F x ∈ K := by
    rw [hK.isClosed.mem_iff_infDist_zero hKne]
    have h1 : Tendsto (fun n => infDist (z (φ n)) K) atTop (𝓝 (infDist (localCoord F x) K)) :=
      ((continuous_infDist_pt K).tendsto _).comp hfx
    have h2 : Tendsto (fun n => infDist (z (φ n)) K) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => infDist_nonneg) (fun n => ?_)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
      obtain ⟨y, hy, hd⟩ := mem_thickening_iff.1 (hzK (φ n))
      exact (infDist_le_dist_of_mem hy).trans hd.le
    exact tendsto_nhds_unique h1 h2
  have hxfr : x ∈ frontier O := by
    refine ⟨hx, fun h => ?_⟩
    rw [hOo.interior_eq] at h
    exact (hAV (hfb.mapsTo h)).2 hfxK
  have hT := (tendsto_at_access hK hKV hVU.2 hQ hlog hA hbank hO hOo hfc hfb hfd hffr hX hxfr hfxK).comp hwx
  obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.1 hT) a ha).exists
  simp only [Function.comp, hwz, Real.dist_eq, sub_zero] at hn
  exact lt_asymm hn (hzQ _)

/-- **Near-wall vanishing**, in the component form used by the read-off theorem. -/
theorem near_all {U V : Window} {K : Set ℂ} {Q : ℂ → ℝ} {m : ℕ} {c : Fin m → Curve}
    (hK : IsCompact K) (hKV : K ⊆ points V) (hVU : insideCompactly V U)
    (hQ : Harmonic (points U \ K) Q) (hlog : LogCharts (points U \ K) (closure (points V)) Q)
    (hbank : ArcVanish c (points U \ K) Q) (hfin : ∀ A, IsComp (points V \ K) A → finiteExceptions c V A)
    {T : Set ℂ} (hT : T.Finite) (hTc : ∀ z ∈ points V \ K,
        connectedComponentIn (points V \ K) z = connectedComponentIn (points U \ K) z ∨
        ∃ s ∈ T, connectedComponentIn (points V \ K) z = connectedComponentIn (points V \ K) s)
    (x : ℂ) {a : ℝ} (ha : 0 < a) :
    ∃ O, IsOpen O ∧ K ⊆ O ∧ O ⊆ points U ∧ ∀ z ∈ connectedComponentIn (points U \ K) x ∩ O, |Q z| ≤ a := by
  have hone : ∀ s : ℂ, ∃ O, IsOpen O ∧ K ⊆ O ∧ ∀ z ∈ connectedComponentIn (points V \ K) s ∩ O, |Q z| ≤ a := by
    intro s
    by_cases hs : s ∈ points V \ K
    · exact near_component hK hKV hVU hQ hlog ⟨s, hs, rfl⟩ hbank (hfin _ ⟨s, hs, rfl⟩) ha
    · refine ⟨univ, isOpen_univ, subset_univ _, fun z hz => ?_⟩
      rw [connectedComponentIn_eq_empty hs] at hz
      exact absurd hz.1 (notMem_empty z)
  choose N hNo hNK hNa using hone
  have hbase : ∃ s₀ : ℂ, ∀ z ∈ points V \ K, connectedComponentIn (points V \ K) z = connectedComponentIn (points U \ K) z →
      z ∈ connectedComponentIn (points U \ K) x → z ∈ connectedComponentIn (points V \ K) s₀ := by
    by_cases h : ∃ s₀ ∈ points V \ K, connectedComponentIn (points V \ K) s₀ = connectedComponentIn (points U \ K) s₀ ∧
        s₀ ∈ connectedComponentIn (points U \ K) x
    · obtain ⟨s₀, -, h2, h3⟩ := h
      refine ⟨s₀, fun z hz _ hzx => ?_⟩
      rw [h2, ← connectedComponentIn_eq h3]
      exact hzx
    · exact ⟨0, fun z hz h1 h2 => absurd ⟨z, hz, h1, h2⟩ h⟩
  obtain ⟨s₀, hs₀⟩ := hbase
  refine ⟨points V ∩ N s₀ ∩ ⋂ s ∈ T, N s, (V.isOpen.inter (hNo _)).inter (hT.isOpen_biInter fun s _ => hNo s),
    fun z hz => ⟨⟨hKV hz, hNK _ hz⟩, mem_iInter₂.2 fun s _ => hNK s hz⟩,
    fun z hz => hVU.2 (subset_closure hz.1.1), fun z hz => ?_⟩
  have hzV : z ∈ points V \ K := ⟨hz.2.1.1, (connectedComponentIn_subset _ _ hz.1).2⟩
  rcases hTc z hzV with h | ⟨s, hs, h⟩
  · exact hNa s₀ z ⟨hs₀ z hzV h hz.1, hz.2.1.2⟩
  · refine hNa s z ⟨h ▸ mem_connectedComponentIn hzV, mem_iInter₂.1 hz.2.2 s hs⟩

end IGBlueprint.Lib.N30_2Fin
