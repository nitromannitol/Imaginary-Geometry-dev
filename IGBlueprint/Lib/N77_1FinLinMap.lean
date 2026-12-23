import IGBlueprint.Lib.N77_1FinLin
import IGBlueprint.Lib.N77_2FinRay
import IGBlueprint.Lib.N77_2FinPas

/-!
# Node 77.1, mixtures: a code has the traversal of its lens

`map_eq`: the path of a code is the traversal of the second line in the lens (`N29_8Plane.map_eq` for two ordered lines).
`path_time`: a change of time of the second line. `exists_log`: a line which is ordered with its translate is, up to a change of time,
the logarithm of a ray. `has_path`, `path_unique`: every scaled lens has a code, and every code has the traversal of the lens.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N77_1Fin.Lin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Geo
open IGBlueprint.Lib.N29_8Plane
open IGBlueprint.Lib.N77_2Fin (Core proper_deck packed_time cuts_of_ordered)

variable {a b : Passage} {l : Lens} {e : PlaneRay} {n j : ℕ} {F : C(Hs,ℂ)} {r : RawCurve} {χ : C(unitInterval,ℝ)}

open QuantumZipper.CA (realMobius) in
/-- **The path of a code is the traversal.** -/
theorem map_eq (hc : Core a.pos b.pos) (he : b.pos = e.tipLog) (hl : l.incident a (a.translate 1)) (hs : l.scaled)
    (hn : denseSeq ℂ n ∈ points l.dom) (hF : ChartOK n (idx l) a.pos F) (hr : PathOK e.tipLog F r χ) :
    (∀ z ∈ H, ext0 F z = l.liftMap z) ∧ Curve.ofRaw r = l.traversal b.packedLine := by
  obtain ⟨t₀, t₁, χ', hT⟩ := trip hc he hl
  set c := l.traversal b.packedLine with hcdef
  have hV := image_eq hc hl hF hn
  have hd := dense hc he hl hT
  obtain ⟨ψ, hψc, hψm, hψ, hψ0, hψ1, hψχ⟩ := exists_reclock hT hV hr hd
  have hFb : BijOn (ext0 F) H (points l.dom) := by
    refine ⟨fun z hz => ?_, hF.injOn, fun w hw => ?_⟩
    · rw [← hV, ← ext0_image]; exact mem_image_of_mem _ hz
    · rw [← hV, ← ext0_image] at hw; exact hw
  have hlb : BijOn l.liftMap H (points l.dom) := ⟨hT.ok.maps, hT.ok.inj.mono H_sub, hT.ok.surj⟩
  obtain ⟨a, b, c', d, hdet, hM⟩ := exists_mob hF.diff hFb hT.ok.diff hlb
  set S := onSet e.tipLog F r χ with hS
  have hψS : ∀ u ∈ S, ψ u ∈ Ioo (0 : ℝ) 1 ∧ value (c.run (ψ u)) = realMobius a b c' d (value (r u)) := by
    intro u hu
    obtain ⟨h1, h2⟩ := reads hT hV hu
    have h3 := hψ u u.2
    have h4 : ψ u ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne h3.1 fun h => ?_, lt_of_le_of_ne h3.2 fun h => ?_⟩
      · have := hψχ u; rw [← h, hT.trav.zero] at this; exact h1.1.ne this
      · have := hψχ u; rw [h, hT.trav.one] at this; exact h1.2.ne this.symm
    refine ⟨h4, ?_⟩
    have h5 := hT.pos_eq h4
    rw [hψχ u] at h5
    obtain ⟨h6, h7⟩ := hM _ (value_mem hu.1).1
    refine h5.symm.trans (hT.ok.inj (Trip.pos_spec ?_).1 (H_sub h6) (h2.trans h7))
    rw [← hψχ u]; exact hT.time_mem h4
  have hne : ∀ u : unitInterval, (𝓝[S] u).NeBot := fun u =>
    mem_closure_iff_nhdsWithin_neBot.1 (hr.dense' u)
  have := hne 0; have := hne 1
  have hSH : ∀ u, ∀ᶠ v in 𝓝[S] u, value (r v) ∈ H := fun u =>
    eventually_mem_nhdsWithin.mono fun v hv => (value_mem hv.1).1
  have hψt : ∀ u, Tendsto (fun v : unitInterval => ψ v) (𝓝[S] u) (𝓝 (ψ u)) := fun u =>
    ((hψc.comp_continuous continuous_subtype_val Subtype.prop).tendsto u).mono_left nhdsWithin_le_nhds
  -- the Möbius map fixes zero and infinity
  obtain ⟨s, hs0, hsM⟩ := mob_dil hdet (F := 𝓝[S] 0) (F' := 𝓝[S] 1) (z := fun u => value (r u)) (hSH 0)
    (by
      have h1 : ContinuousAt value (r 0) := by rw [hr.start]; exact N1_1.continuousAt_value 0
      have h2 := (h1.tendsto.comp (r.continuous.tendsto 0)).mono_left (nhdsWithin_le_nhds (s := S))
      rw [hr.start] at h2; exact h2)
    (by
      have h1 := hT.trav.path 0 ⟨le_rfl, one_pos⟩
      have h2 : Tendsto (fun v : unitInterval => ψ v) (𝓝[S] 0) (𝓝[Ico 0 1] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨hψ0 ▸ hψt 0, eventually_mem_nhdsWithin.mono fun v hv =>
          Ioo_subset_Ico_self (hψS v hv).1⟩
      have h3 := h1.tendsto.comp h2
      rw [hT.trav.start] at h3
      exact h3.congr' (eventually_mem_nhdsWithin.mono fun v hv => (hψS v hv).2))
    (hSH 1)
    (by
      refine far_of_pole (((r.continuous.tendsto 1).mono_left (nhdsWithin_le_nhds (s := S))).congr' ?_ |>.trans (by rw [hr.fin]))
      exact eventually_mem_nhdsWithin.mono fun v hv => (value_mem hv.1).2.symm)
    (by
      have h2 : Tendsto (fun v : unitInterval => ψ v) (𝓝[S] 1) (𝓝[<] 1) :=
        tendsto_nhdsWithin_iff.2 ⟨hψ1 ▸ hψt 1, eventually_mem_nhdsWithin.mono fun v hv => (hψS v hv).1.2⟩
      exact (hT.trav.far.comp h2).congr' (eventually_mem_nhdsWithin.mono fun v hv => by
        show ‖value (c.run (ψ v))‖ = _
        rw [(hψS v hv).2]))
  -- the scale
  have hs1 : s = 1 := by
    obtain ⟨z, hz, h1⟩ := hF.scale
    obtain ⟨w, hw, hw1, h2⟩ := hs
    change l.project w = planeList (idx l) at h2
    obtain ⟨h3, h4⟩ := hM z z.2
    have h5 : l.project (realMobius a b c' d z) = l.project w := by
      rw [h2, ← h1, ← ext0_eq (F : Hs → ℂ) z.2, h4]; rfl
    have h6 := (proj_inj hc hl).injOn h3 hw h5
    rw [hsM _ z.2] at h6
    have h7 := congrArg norm h6
    rw [norm_mul, hz, hw1, Complex.norm_real, Real.norm_of_nonneg hs0.le, mul_one] at h7
    exact h7
  subst hs1
  have hid : ∀ z ∈ H, realMobius a b c' d z = z := fun z hz => by rw [hsM z hz]; simp
  refine ⟨fun z hz => by rw [(hM z hz).2, hid z hz], ?_⟩
  -- the path
  have hcc : ContinuousOn c.run (Icc (0 : ℝ) 1) := N1_2.continuousOn_run _
  have hrun : ∀ u : unitInterval, r u = c.run (ψ u) := by
    have h1 : Continuous fun u : unitInterval => c.run (ψ u) :=
      (hcc.comp hψc fun u hu => hψ u hu).comp_continuous continuous_subtype_val Subtype.prop
    have h2 : closure S ⊆ {u | r u = c.run (ψ u)} := closure_minimal (fun u hu => by
      obtain ⟨h3, h4⟩ := hψS u hu
      show r u = c.run (ψ u)
      rw [← run_pt hT _ h3, h4, hid _ (value_mem hu.1).1, (value_mem hu.1).2]) (isClosed_eq r.continuous h1)
    rw [hr.dense'.closure_eq] at h2
    exact fun u => h2 (mem_univ u)
  have h1 : Curve.ofFun (c.run ∘ ψ) = Curve.ofRaw r := N1_2.ofFun_eq_ofRaw hrun
  rw [← h1, StrongMarkov.ofFun_comp' hcc hψ hψc hψm hψ0 hψ1]
  exact N1_2.ofFun_run (N4_3Rep.hasRep c)


/-- The clock of a code is in the unit interval. -/
theorem clock_mem {M : ℝ → ℂ} (h : PathOK M F r χ) (u : unitInterval) : χ u ∈ Icc (0 : ℝ) 1 := by
  have hd : Dense {u : unitInterval | χ u ∈ Ioo (0 : ℝ) 1} := by
    refine (isBasis_countableBasis unitInterval).dense_iff.2 fun B hB _ => ?_
    obtain ⟨i, hi, hr⟩ := h.dense B hB
    exact ⟨_, hi, (h.on i hr).1⟩
  have h1 : closure {u : unitInterval | χ u ∈ Ioo (0 : ℝ) 1} ⊆ χ ⁻¹' Icc 0 1 :=
    closure_minimal (fun u hu => Ioo_subset_Icc_self hu) (isClosed_Icc.preimage χ.continuous)
  rw [hd.closure_eq] at h1
  exact h1 (mem_univ u)

theorem il_eq (t : ℝ) : N29_8Geo.il t = N74_1Ray.sig t := rfl

/-- **A change of time of the second line.** -/
theorem path_time {M : ℝ → ℂ} (h : PathOK M F r χ) (c : ℝ ≃o ℝ) : ∃ χ', PathOK (M ∘ c) F r χ' := by
  obtain ⟨E,E0,E1,Es⟩ := N77_2Fin.exists_iso (g := fun t => N74_1Ray.sig (c.symm t))
    (fun s t hst => N74_1Ray.sig_strictMono (c.symm.strictMono hst))
    (fun t => ⟨N74_1Ray.sig_pos _,N74_1Ray.sig_lt_one _⟩) fun x hx => by
      obtain ⟨t,rfl⟩ := N77_2Fin.sig_onto hx
      exact ⟨c t,by simp⟩
  let χ' : C(unitInterval,ℝ) := ⟨fun u => (E ⟨χ u,clock_mem h u⟩ : ℝ),
    continuous_subtype_val.comp (E.continuous.comp (χ.continuous.subtype_mk _))⟩
  have hχ (u : unitInterval) : χ' u = E ⟨χ u,clock_mem h u⟩ := rfl
  have key (t : ℝ) (x : unitInterval) (hx : (x : ℝ) = N74_1Ray.sig t) : (E x : ℝ) = N74_1Ray.sig (c.symm t) := by
    rw [←Es t]; congr 2; exact Subtype.ext hx
  refine ⟨χ',h.start,h.fin,fun q hq => ?_,h.dense,fun i hi => ?_,fun t z hz => ?_⟩
  · exact E.monotone (show (⟨χ q.1,_⟩ : unitInterval) ≤ ⟨χ q.2,_⟩ from h.mono q hq)
  · obtain ⟨h1,h2⟩ := h.on i hi
    obtain ⟨t,ht⟩ := N77_2Fin.sig_onto h1
    have h3 : χ' (denseSeq unitInterval i) = N74_1Ray.sig (c.symm t) := key t _ ht.symm
    rw [h3]
    refine ⟨⟨N74_1Ray.sig_pos _,N74_1Ray.sig_lt_one _⟩,?_⟩
    rw [h2,←ht,show N29_5Fin.lt (N74_1Ray.sig t) = t from N74_1Ray.log_sig t,Function.comp_apply,
      show N29_5Fin.lt (N74_1Ray.sig (c.symm t)) = c.symm t from N74_1Ray.log_sig _,OrderIso.apply_symm_apply]
  · have h1 := h.cover (c t) z hz
    rw [il_eq] at h1 ⊢
    have h2 := key (c t) ⟨N74_1Ray.sig (c t),N74_1Ray.sig_mem _⟩ rfl
    rw [OrderIso.symm_apply_apply] at h2
    rw [←h2]
    exact ⟨E.strictMono (show (⟨χ 0,_⟩ : unitInterval) < ⟨_,_⟩ from h1.1),E.strictMono (show (⟨_,_⟩ : unitInterval) < ⟨χ 1,_⟩ from h1.2)⟩

/-- **A line below its translate is the logarithm of a ray**, up to a change of time. -/
theorem exists_log {f : ℝ → ℂ} (h : N77_2Fin.Cuts f) : ∃ (e : PlaneRay) (c : ℝ ≃o ℝ), e.tipLog = f ∘ c := by
  obtain ⟨e,c,h1,h2,-⟩ := h.exists_banked
  have hcont : Continuous e.tipLog := continuous_tipLog h1.gen h1.ne
  have hexp (t : ℝ) : Complex.exp (e.tipLog t) = e.η t := exp_tipLog (N24_5Ray.atTip_of_generated h1.gen t) (h1.ne t)
  obtain ⟨m,hm⟩ := exp_eq_deck ((hexp 0).trans (h2 0))
  have h3 : e.tipLog = deck m ∘ f ∘ c := funext fun t => log_unique hcont
    ((proper_deck h.line m).cont.comp c.continuous) (fun t => by
      rw [hexp,h2]; exact (N29_5Fin.exp_deck m _).symm) hm t
  refine ⟨e.addIndex (-m),c,funext fun t => ?_⟩
  rw [N29_1.tipLog_addIndex,h3]
  show deck (-m) (deck m (f (c t))) = f (c t)
  exact N77_2Fin.deck_cancel m _

theorem cuts_right {f g : ℝ → ℂ} (h : Core f g) : N77_2Fin.Cuts g := by
  have t := h.trans (-1)
  have e : deck (-1) ∘ deck 1 ∘ f = f := by rw [N77_2Fin.deck_comp]; simp [deck_zero_comp]
  have h3 := N77_2Fin.below_trans h.lg (proper_deck h.lf 1) h.hi (-1)
  rw [e] at h3
  refine N77_2Fin.cuts_of h.lg (proper_deck h.lf 1) h.lf h.hi (N77_2Fin.below_trans h.lf h.lg h.lo 1) h3 h.lo h.n2 fun s t hst hs => ?_
  obtain ⟨x,y,h1,h2⟩ := N77_2Fin.sub_symm h.lf h.lg hst hs
  exact h.n1 x y h1 h2

/-- **Every scaled lens has a code.** -/
theorem has_path (hc : Core a.pos b.pos) (hl : l.incident a (a.translate 1)) (hs : l.scaled) (hn : denseSeq ℂ n ∈ points l.dom) :
    ∃ (c : ℝ ≃o ℝ) (F : C(Hs,ℂ)) (r : RawCurve) (χ : C(unitInterval,ℝ)), ChartOK n (idx l) a.pos F ∧ PathOK (b.pos ∘ c) F r χ ∧
      Curve.ofRaw r = l.traversal b.packedLine := by
  obtain ⟨e,c,he⟩ := exists_log (cuts_right hc)
  let b' : Passage := {b with pos := b.pos ∘ c}
  have hc' : Core a.pos b'.pos := hc.time (OrderIso.refl ℝ) c
  have hp : b'.packedLine = b.packedLine := packed_time hc.lg c rfl
  obtain ⟨t₀,t₁,χ,hT⟩ := trip (b := b') hc' he.symm hl
  have hL := lift_ok hc hl
  refine ⟨c,lensF hL,(l.traversal b'.packedLine).rep,lensX hT.trav.cont,chart_ok hc hl hs hL hn,?_,?_⟩
  · rw [←he]
    exact path_ok hT (dense (b := b') hc' he.symm hl hT) hL
  · rw [hp]; exact N1_2.ofRaw_rep (N4_3Rep.hasRep _)

/-- **Every code has the traversal of the lens.** -/
theorem path_unique (hc : Core a.pos b.pos) (hl : l.incident a (a.translate 1)) (hs : l.scaled) (hn : denseSeq ℂ n ∈ points l.dom)
    (hF : ChartOK n (idx l) a.pos F) (hr : PathOK b.pos F r χ) : Curve.ofRaw r = l.traversal b.packedLine := by
  obtain ⟨e,c,he⟩ := exists_log (cuts_right hc)
  let b' : Passage := {b with pos := b.pos ∘ c}
  have hc' : Core a.pos b'.pos := hc.time (OrderIso.refl ℝ) c
  have hp : b'.packedLine = b.packedLine := packed_time hc.lg c rfl
  obtain ⟨χ',h1⟩ := path_time hr c
  rw [←he] at h1
  rw [(map_eq (b := b') hc' he.symm hl hs hn hF h1).2,hp]

end IGBlueprint.Lib.N77_1Fin.Lin
