import IGBlueprint.Lib.N28_4Tail
import IGBlueprint.Lib.N28_4Simple
import IGBlueprint.Lib.N28_4PathLimit
import IGBlueprint.Lib.N29_1C

/-! Node 28.4: two ray paths with a common tail have a first common tail (IG 12082–90).
No ray returns to the seed of the other one (polarity), so the clock change between the two
rays along the tail has a smallest starting time. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_4

open IGBlueprint.Lib.N24_5Ray IGBlueprint.Lib.N4_3Rep

local notation "I" => unitInterval

/-- A clock change from `a` to `b` on a half line. -/
def Clk (a b : Passage) (s t : ℝ) : Prop :=
  ∃ χ : ℝ → ℝ, StrictMonoOn χ (Ici s) ∧ ContinuousOn χ (Ici s) ∧ χ s = t ∧
    EqOn (b.pos ∘ χ) a.pos (Ici s) ∧ Tendsto χ atTop atTop

/-- Two continuous lifts of one path through `b` which meet once agree. -/
theorem clk_agree {b : Passage} (hb : Tame b) {S : Set ℝ} (hS : IsPreconnected S) {ψ χ : ℝ → ℝ}
    (hψ : ContinuousOn ψ S) (hχ : ContinuousOn χ S) (he : EqOn (b.pos ∘ ψ) (b.pos ∘ χ) S)
    {x : ℝ} (hx : x ∈ S) (h : ψ x = χ x) : EqOn ψ χ S := by
  haveI := Subtype.preconnectedSpace hS
  have hψ' : Continuous fun u : S => ψ u := continuousOn_iff_continuous_restrict.1 hψ
  have hχ' : Continuous fun u : S => χ u := continuousOn_iff_continuous_restrict.1 hχ
  set A : Set S := {u | ψ u = χ u} with hA
  have hcl : IsClosed A := isClosed_eq hψ' hχ'
  have hop : IsOpen A := by
    refine isOpen_iff_mem_nhds.2 fun u hu => ?_
    have hu' : ψ u = χ u := hu
    obtain ⟨d, hd, -, -, hinj, -⟩ := hb.arcs (ψ u)
    have h1 : ∀ᶠ v : S in 𝓝 u, ψ v ∈ Icc (ψ u - d) (ψ u + d) :=
      hψ'.continuousAt.eventually (Icc_mem_nhds (by linarith) (by linarith))
    have h2 : ∀ᶠ v : S in 𝓝 u, χ v ∈ Icc (ψ u - d) (ψ u + d) :=
      hχ'.continuousAt.eventually (Icc_mem_nhds (by linarith) (by linarith))
    filter_upwards [h1, h2] with v hv1 hv2
    exact hinj hv1 hv2 (he v.2)
  have huniv : A = univ := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨⟨x, hx⟩, h⟩
  intro u hu
  have : (⟨u, hu⟩ : S) ∈ A := huniv ▸ mem_univ _
  exact this

/-- One clock change cannot stay strictly ahead of another. -/
theorem clk_not_lt {a b : Passage} (ha : Tame a) {m : ℝ} {φ₁ φ₂ : ℝ → ℝ}
    (h1 : StrictMonoOn φ₁ (Ici m)) (c1 : ContinuousOn φ₁ (Ici m))
    (c2 : ContinuousOn φ₂ (Ici m)) (e1 : EqOn (b.pos ∘ φ₁) a.pos (Ici m))
    (e2 : EqOn (b.pos ∘ φ₂) a.pos (Ici m)) (t1 : Tendsto φ₁ atTop atTop)
    (hlt : ∀ u, m ≤ u → φ₁ u < φ₂ u) : False := by
  have step : ∀ u, ∃ v, m ≤ u → u < v ∧ φ₁ v = φ₂ u := by
    intro u
    by_cases hu : m ≤ u
    swap
    · exact ⟨0, fun h => absurd h hu⟩
    obtain ⟨v, hv1, hv2⟩ :=
      ((t1.eventually_ge_atTop (φ₂ u)).and (eventually_ge_atTop u)).exists
    have := intermediate_value_Icc hv2 (c1.mono fun w hw => hu.trans hw.1)
    obtain ⟨z, hz, hzv⟩ := this ⟨(hlt u hu).le, hv1⟩
    refine ⟨z, fun _ => ⟨lt_of_le_of_ne hz.1 fun h => ?_, hzv⟩⟩
    rw [← h] at hzv
    exact (hlt u hu).ne hzv
  choose next hnext using step
  set U : ℕ → ℝ := fun n => next^[n] m with hU
  have hU0 : U 0 = m := rfl
  have hsucc : ∀ n, U (n + 1) = next (U n) := fun n => Function.iterate_succ_apply' next n m
  have hmU : ∀ n, m ≤ U n := by
    intro n
    induction n with
    | zero => exact le_of_eq hU0.symm
    | succ n ih =>
      rw [hsucc]
      exact ih.trans (hnext _ ih).1.le
  have hstep : ∀ n, φ₁ (U (n + 1)) = φ₂ (U n) := fun n => by
    rw [hsucc]
    exact (hnext _ (hmU n)).2
  have hmono : Monotone U := monotone_nat_of_le_succ fun n => by
    rw [hsucc]
    exact (hnext _ (hmU n)).1.le
  have hpos : ∀ n, a.pos (U n) = a.pos m := by
    intro n
    induction n with
    | zero => rw [hU0]
    | succ n ih =>
      rw [← ih, ← e1 (hmU (n + 1)), ← e2 (hmU n)]
      simp only [Function.comp_apply, hstep n]
  by_cases hbd : BddAbove (range U)
  · have hL : Tendsto U atTop (𝓝 (⨆ n, U n)) := tendsto_atTop_ciSup hmono hbd
    set L := ⨆ n, U n
    have hmL : m ≤ L := by
      have := le_ciSup hbd 0
      rwa [hU0] at this
    have l1 : Tendsto (fun n => φ₁ (U (n + 1))) atTop (𝓝 (φ₁ L)) :=
      (c1 L hmL).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hL.comp (tendsto_add_atTop_nat 1), Eventually.of_forall fun n => hmU (n + 1)⟩)
    have l2 : Tendsto (fun n => φ₂ (U n)) atTop (𝓝 (φ₂ L)) :=
      (c2 L hmL).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hL, Eventually.of_forall fun n => hmU n⟩)
    have : φ₁ L = φ₂ L := tendsto_nhds_unique l1 (l2.congr fun n => (hstep n).symm)
    exact (hlt L hmL).ne this
  · have hbig : Tendsto U atTop atTop := tendsto_atTop_atTop_of_monotone' hmono hbd
    obtain ⟨n, hn⟩ := ((ha.proper.comp hbig).eventually_gt_atTop ‖a.pos m‖).exists
    rw [Function.comp_apply, hpos] at hn
    exact lt_irrefl _ hn

/-- Any two clock changes agree on their common half line. -/
theorem clk_same {a b : Passage} (ha : Tame a) (hb : Tame b) {m : ℝ} {φ₁ φ₂ : ℝ → ℝ}
    (h1 : StrictMonoOn φ₁ (Ici m)) (h2 : StrictMonoOn φ₂ (Ici m))
    (c1 : ContinuousOn φ₁ (Ici m)) (c2 : ContinuousOn φ₂ (Ici m))
    (e1 : EqOn (b.pos ∘ φ₁) a.pos (Ici m)) (e2 : EqOn (b.pos ∘ φ₂) a.pos (Ici m))
    (t1 : Tendsto φ₁ atTop atTop) (t2 : Tendsto φ₂ atTop atTop) : EqOn φ₁ φ₂ (Ici m) := by
  by_cases h : ∃ x, m ≤ x ∧ φ₁ x = φ₂ x
  · obtain ⟨x, hx, hxe⟩ := h
    exact clk_agree hb isPreconnected_Ici c1 c2 (fun u hu => (e1 hu).trans (e2 hu).symm) hx hxe
  exfalso
  have key : ∀ {ψ χ : ℝ → ℝ}, ContinuousOn ψ (Ici m) → ContinuousOn χ (Ici m) →
      (∀ x, m ≤ x → ψ x ≠ χ x) → ψ m < χ m → ∀ u, m ≤ u → ψ u < χ u := by
    intro ψ χ cψ cχ hne h0 u hu
    by_contra hcon
    have := intermediate_value_Icc (f := fun x => ψ x - χ x) hu
      ((cψ.sub cχ).mono fun w hw => hw.1)
    obtain ⟨z, hz, hz0⟩ := this ⟨(sub_neg.2 h0).le, sub_nonneg.2 (not_lt.1 hcon)⟩
    exact hne z hz.1 (sub_eq_zero.1 hz0)
  have hne : ∀ x, m ≤ x → φ₁ x ≠ φ₂ x := fun x hx hxe => h ⟨x, hx, hxe⟩
  rcases lt_or_gt_of_ne (hne m le_rfl) with h0 | h0
  · exact clk_not_lt ha h1 c1 c2 e1 e2 t1 (key c1 c2 hne h0)
  · exact clk_not_lt ha h2 c2 c1 e2 e1 t2 (key c2 c1 (fun x hx => (hne x hx).symm) h0)

/-- A clock change restricts to later times. -/
theorem clk_restrict {a b : Passage} {s u : ℝ} (hu : s ≤ u) {χ : ℝ → ℝ}
    (hm : StrictMonoOn χ (Ici s)) (hc : ContinuousOn χ (Ici s))
    (he : EqOn (b.pos ∘ χ) a.pos (Ici s)) (ht : Tendsto χ atTop atTop) : Clk a b u (χ u) :=
  ⟨χ, hm.mono (Ici_subset_Ici.2 hu), hc.mono (Ici_subset_Ici.2 hu), rfl,
    he.mono (Ici_subset_Ici.2 hu), ht⟩

/-- The time of `b` at which a clock change from a given time of `a` starts is determined. -/
theorem clk_unique {a b : Passage} (ha : Tame a) (hb : Tame b) {s t t' : ℝ}
    (h : Clk a b s t) (h' : Clk a b s t') : t = t' := by
  obtain ⟨χ, hm, hc, hs, he, htop⟩ := h
  obtain ⟨χ', hm', hc', hs', he', htop'⟩ := h'
  rw [← hs, ← hs']
  exact clk_same ha hb hm hm' hc hc' he he' htop htop' self_mem_Ici

/-- **There is a first clock change.** -/
theorem exists_least_clk {a b : Passage} (ha : Tame a) (hb : Tame b) {z w : ℂ} (hzw : z ≠ w)
    (haz : Tendsto a.pos atBot (𝓝 z)) (hbw : Tendsto b.pos atBot (𝓝 w))
    (haw : ∀ u, a.pos u ≠ w) (hbz : ∀ v, b.pos v ≠ z) (hne : ∃ s t, Clk a b s t) :
    ∃ s₀ t₀, Clk a b s₀ t₀ ∧ ∀ s t, Clk a b s t → s₀ ≤ s ∧ t₀ ≤ t := by
  set S : Set ℝ := {s | ∃ t, Clk a b s t} with hSdef
  have hup : ∀ s ∈ S, ∀ u, s ≤ u → u ∈ S := by
    rintro s ⟨t, χ, hm, hc, -, he, htop⟩ u hu
    exact ⟨χ u, clk_restrict hu hm hc he htop⟩
  set ψ : ℝ → ℝ := fun s => Classical.epsilon (Clk a b s) with hψ
  have hψS : ∀ s ∈ S, Clk a b s (ψ s) := fun s hs => Classical.epsilon_spec hs
  -- on each half line of `S` the chosen values form a clock change
  have hloc : ∀ s ∈ S, StrictMonoOn ψ (Ici s) ∧ ContinuousOn ψ (Ici s) ∧
      EqOn (b.pos ∘ ψ) a.pos (Ici s) ∧ Tendsto ψ atTop atTop := by
    intro s hs
    obtain ⟨χ, hm, hc, -, he, htop⟩ := hψS s hs
    have heq : EqOn χ ψ (Ici s) := fun u hu =>
      clk_unique ha hb (clk_restrict hu hm hc he htop) (hψS u (hup s hs u hu))
    refine ⟨hm.congr heq, hc.congr heq.symm, fun u hu => ?_, ?_⟩
    · have := he hu
      simp only [Function.comp_apply] at this ⊢
      rw [← heq hu]
      exact this
    · refine htop.congr' ?_
      filter_upwards [eventually_ge_atTop s] with u hu using heq hu
  have hS0 : S.Nonempty := by
    obtain ⟨s, t, h⟩ := hne
    exact ⟨s, t, h⟩
  have hbdd : BddBelow S := by
    by_contra h
    have hall : ∀ s, s ∈ S := fun s => by
      obtain ⟨y, hy, hys⟩ := not_bddBelow_iff.1 h s
      exact hup y hy s hys.le
    have hψm : StrictMono ψ := fun x y hxy =>
      (hloc x (hall x)).1 self_mem_Ici hxy.le hxy
    have hψe : ∀ u, b.pos (ψ u) = a.pos u := fun u => (hloc u (hall u)).2.2.1 self_mem_Ici
    by_cases hb2 : BddBelow (range ψ)
    · have h1 : Tendsto ψ atBot (𝓝 (⨅ u, ψ u)) := tendsto_atBot_ciInf hψm.monotone hb2
      have h2 := (hb.cont.tendsto _).comp h1
      have : b.pos (⨅ u, ψ u) = z := tendsto_nhds_unique h2 (haz.congr fun u => (hψe u).symm)
      exact hbz _ this
    · have h1 : Tendsto ψ atBot atBot := tendsto_atBot_atBot_of_monotone' hψm.monotone hb2
      have h2 := hbw.comp h1
      exact hzw (tendsto_nhds_unique haz (h2.congr fun u => hψe u))
  set s₀ := sInf S with hs₀
  have hIoi : ∀ u, s₀ < u → u ∈ S := fun u hu => by
    obtain ⟨y, hy, hyu⟩ := exists_lt_of_csInf_lt hS0 hu
    exact hup y hy u hyu.le
  have hmid : ∀ u, s₀ < u → (s₀ + u) / 2 ∈ S ∧ (s₀ + u) / 2 < u ∧ s₀ < (s₀ + u) / 2 :=
    fun u hu => ⟨hIoi _ (by linarith), by linarith, by linarith⟩
  have hψm : StrictMonoOn ψ (Ioi s₀) := fun x hx y _ hxy =>
    (hloc x (hIoi x hx)).1 self_mem_Ici hxy.le hxy
  have hψe : ∀ u, s₀ < u → b.pos (ψ u) = a.pos u := fun u hu =>
    (hloc u (hIoi u hu)).2.2.1 self_mem_Ici
  have hψc : ∀ u, s₀ < u → ContinuousAt ψ u := fun u hu => by
    obtain ⟨h1, h2, -⟩ := hmid u hu
    exact (hloc _ h1).2.1.continuousAt (Ici_mem_nhds h2)
  have hapos : Tendsto a.pos (𝓝[>] s₀) (𝓝 (a.pos s₀)) :=
    (ha.cont.tendsto s₀).mono_left nhdsWithin_le_nhds
  have hev : (b.pos ∘ ψ) =ᶠ[𝓝[>] s₀] a.pos :=
    eventually_nhdsWithin_of_forall fun u hu => hψe u hu
  have hbb : BddBelow (ψ '' Ioi s₀) := by
    by_contra h
    have h1 : Tendsto ψ (𝓝[>] s₀) atBot := by
      refine tendsto_atBot.2 fun M => ?_
      obtain ⟨_, ⟨x, hx, rfl⟩, hxM⟩ := not_bddBelow_iff.1 h M
      filter_upwards [Ioo_mem_nhdsGT hx] with u hu
      exact (hψm hu.1 hx hu.2).le.trans hxM.le
    have h2 := hbw.comp h1
    exact haw s₀ (tendsto_nhds_unique hapos (h2.congr' hev))
  set c := sInf (ψ '' Ioi s₀) with hc
  have hlim : Tendsto ψ (𝓝[>] s₀) (𝓝 c) := hψm.monotoneOn.tendsto_nhdsGT hbb
  have hbc : b.pos c = a.pos s₀ :=
    tendsto_nhds_unique (((hb.cont.tendsto c).comp hlim).congr' hev) hapos
  set χ : ℝ → ℝ := fun u => if u ≤ s₀ then c else ψ u with hχ
  have hχ0 : χ s₀ = c := by simp only [hχ, le_refl, if_true]
  have hχ1 : ∀ u, s₀ < u → χ u = ψ u := fun u hu => by simp only [hχ, if_neg (not_le.2 hu)]
  have hχm : StrictMonoOn χ (Ici s₀) := by
    intro x hx y _ hxy
    have hy : s₀ < y := lt_of_le_of_lt hx hxy
    rcases (show s₀ ≤ x from hx).eq_or_lt with hx0 | hx0
    · rw [← hx0, hχ0, hχ1 y hy]
      obtain ⟨-, h2, h3⟩ := hmid y hy
      exact lt_of_le_of_lt (csInf_le hbb (mem_image_of_mem _ h3)) (hψm h3 hy h2)
    · rw [hχ1 x hx0, hχ1 y hy]
      exact hψm hx0 hy hxy
  have hχc : ContinuousOn χ (Ici s₀) := by
    intro u hu
    rcases (show s₀ ≤ u from hu).eq_or_lt with hu0 | hu0
    · rw [← hu0]
      refine continuousWithinAt_Ioi_iff_Ici.1 ?_
      show Tendsto χ (𝓝[>] s₀) (𝓝 (χ s₀))
      rw [hχ0]
      exact hlim.congr' (eventually_nhdsWithin_of_forall fun x hx => (hχ1 x hx).symm)
    · refine ((hψc u hu0).congr ?_).continuousWithinAt
      filter_upwards [Ioi_mem_nhds hu0] with x hx using (hχ1 x hx).symm
  have hχe : EqOn (b.pos ∘ χ) a.pos (Ici s₀) := by
    intro u hu
    rcases (show s₀ ≤ u from hu).eq_or_lt with hu0 | hu0
    · rw [← hu0, Function.comp_apply, hχ0]
      exact hbc
    · rw [Function.comp_apply, hχ1 u hu0]
      exact hψe u hu0
  have hχt : Tendsto χ atTop atTop := by
    have h1 := (hloc (s₀ + 1) (hIoi _ (by linarith))).2.2.2
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop s₀] with u hu using (hχ1 u hu).symm
  have hfirst : Clk a b s₀ c := ⟨χ, hχm, hχc, hχ0, hχe, hχt⟩
  refine ⟨s₀, c, hfirst, fun s t h => ?_⟩
  have hs : s₀ ≤ s := csInf_le hbdd ⟨t, h⟩
  refine ⟨hs, ?_⟩
  have : t = χ s := clk_unique ha hb h (clk_restrict hs hχm hχc hχe hχt)
  rw [this, ← hχ0]
  exact hχm.monotoneOn self_mem_Ici hs hs

/-! ### Clock changes and common tails of the curves -/

/-- The logit time of a point of the open unit interval. -/
def logit (x : ℝ) : ℝ := Real.log (x / (1 - x))

theorem sig_logit {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : sig (logit x) = x := by
  have h2 : 0 < x / (1 - x) := div_pos h0 (sub_pos.2 h1)
  have h3 : (1 : ℝ) - x ≠ 0 := (sub_pos.2 h1).ne'
  unfold sig logit
  rw [Real.exp_log h2]
  field_simp
  ring

/-- A clock change of the unit interval sends inner points to inner points. -/
theorem orderIso_inner (e : I ≃o I) {x : I} (hx : (x : ℝ) ∈ Ioo (0 : ℝ) 1) :
    (e x : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  constructor
  · have : e ⊥ < e x := e.lt_iff_lt.2 (show (0 : ℝ) < x from hx.1)
    rw [e.map_bot] at this
    exact this
  · have : e x < e ⊤ := e.lt_iff_lt.2 (show (x : ℝ) < 1 from hx.2)
    rw [e.map_top] at this
    exact this

/-- A final part of a path without pauses is a reparametrized affine read of the path. -/
theorem run_final_part {g : ℝ → Sph} (hg : ContinuousOn g I)
    (hnp : ∀ x y : I, x < y → ¬ ∀ z ∈ Icc x y, g z = g x) {φ : I ≃o I}
    (hφ : ∀ u : I, (Curve.ofFun g).run u = g (φ u)) {r : I} (hr : (r : ℝ) ∈ Ioo (0 : ℝ) 1) :
    ∃ χ : I ≃o I, (Curve.ofFun g).part r 1 = Curve.ofFun (fun x => g (φ r + (1 - φ r) * x)) ∧
      ∀ u : I, ((Curve.ofFun g).part r 1).run u = g (φ r + (1 - φ r) * (χ u : ℝ)) := by
  set α : ℝ := (φ r : ℝ) with hα
  have hα01 : α ∈ Ioo (0 : ℝ) 1 := orderIso_inner φ hr
  have hpos : 0 < 1 - α := sub_pos.2 hα01.2
  have hmap : MapsTo (fun x : ℝ => α + (1 - α) * x) I I := fun x hx =>
    ⟨by nlinarith [hx.1, hα01.1], by nlinarith [hx.2]⟩
  set G : ℝ → Sph := fun x => g (α + (1 - α) * x) with hG
  have hGc : ContinuousOn G I :=
    hg.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn hmap
  have hGnp : ∀ x y : I, x < y → ¬ ∀ z ∈ Icc x y, G z = G x := by
    intro x y hxy h
    have hxy' : (x : ℝ) < y := hxy
    refine hnp ⟨_, hmap x.2⟩ ⟨_, hmap y.2⟩ ?_ fun z hz => ?_
    · show α + (1 - α) * x < α + (1 - α) * y
      have := mul_lt_mul_of_pos_left hxy' hpos
      linarith
    have h1 : α + (1 - α) * (x : ℝ) ≤ z := hz.1
    have h2 : (z : ℝ) ≤ α + (1 - α) * y := hz.2
    have hx1 : (x : ℝ) ≤ (z - α) / (1 - α) := by
      rw [le_div_iff₀ hpos]
      linarith
    have hy1 : ((z : ℝ) - α) / (1 - α) ≤ y := by
      rw [div_le_iff₀ hpos]
      linarith
    have hm : ((z : ℝ) - α) / (1 - α) ∈ I := ⟨x.2.1.trans hx1, hy1.trans y.2.2⟩
    have := h ⟨_, hm⟩ ⟨hx1, hy1⟩
    have hz' : α + (1 - α) * (((z : ℝ) - α) / (1 - α)) = z := by
      field_simp
      ring
    simp only [hG, hz'] at this
    exact this
  have hpart : (Curve.ofFun g).part r 1 = Curve.ofFun G := by
    have := N27_5.part_ofFun_param hg hφ (r := r) (s := 1) hr.2
    have htop : (φ 1 : ℝ) = 1 := congrArg Subtype.val φ.map_top
    rw [htop] at this
    exact this
  obtain ⟨χ, hχ⟩ := run_param_of_noPause hGc hGnp
  exact ⟨χ, hpart, fun u => by rw [hpart]; exact hχ u⟩

/-- A pair of the common tail gives a clock change. -/
theorem clk_of_tailPair {a b : Passage} (ha : Tame a) (hb : Tame b) {g h : ℝ → Sph}
    (hg : ContinuousOn g I) (hh : ContinuousOn h I)
    (hga : ∀ u, g (sig u) = pt (a.pos u)) (hhb : ∀ u, h (sig u) = pt (b.pos u))
    {φ χ : I ≃o I} (hφ : ∀ u : I, (Curve.ofFun g).run u = g (φ u))
    (hχ : ∀ u : I, (Curve.ofFun h).run u = h (χ u)) {r q : I}
    (hmem : ((r : ℝ), (q : ℝ)) ∈ (Curve.ofFun g).tailPairs (Curve.ofFun h)) :
    Clk a b (logit (φ r)) (logit (χ q)) := by
  obtain ⟨hr, hq, hpart⟩ :
      (r : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ (q : ℝ) ∈ Ioo (0 : ℝ) 1 ∧
        (Curve.ofFun g).part r 1 = (Curve.ofFun h).part q 1 := hmem
  obtain ⟨φ₁, -, h1⟩ := run_final_part hg (noPause_of_sig ha hga) hφ hr
  obtain ⟨φ₂, -, h2⟩ := run_final_part hh (noPause_of_sig hb hhb) hχ hq
  set α : ℝ := (φ r : ℝ) with hα
  set β : ℝ := (χ q : ℝ) with hβ
  have hα01 : α ∈ Ioo (0 : ℝ) 1 := orderIso_inner φ hr
  have hβ01 : β ∈ Ioo (0 : ℝ) 1 := orderIso_inner χ hq
  have hα' : 0 < 1 - α := sub_pos.2 hα01.2
  have hβ' : 0 < 1 - β := sub_pos.2 hβ01.2
  set ρ : I ≃o I := φ₁.symm.trans φ₂ with hρ
  have hkey : ∀ x : I, g (α + (1 - α) * x) = h (β + (1 - β) * (ρ x : ℝ)) := by
    intro x
    have e1 := h1 (φ₁.symm x)
    have e2 := h2 (φ₁.symm x)
    rw [hpart] at e1
    rw [e1, φ₁.apply_symm_apply] at e2
    exact e2
  set R : ℝ → ℝ := fun x => (ρ (projIcc 0 1 zero_le_one x) : ℝ) with hR
  have hRc : Continuous R :=
    continuous_subtype_val.comp (ρ.continuous.comp continuous_projIcc)
  have hRI : ∀ x (hx : x ∈ I), R x = ρ ⟨x, hx⟩ := fun x hx => by
    simp only [hR, projIcc_of_mem zero_le_one hx]
  set s := logit α with hs
  have hsigs : sig s = α := sig_logit hα01.1 hα01.2
  set X : ℝ → ℝ := fun u => (sig u - α) / (1 - α) with hX
  have hXm : StrictMono X := fun u v huv =>
    div_lt_div_of_pos_right (sub_lt_sub_right (sig_strictMono huv) _) hα'
  have hXI : ∀ u, s ≤ u → X u ∈ I ∧ X u < 1 := by
    intro u hu
    have h0 : α ≤ sig u := hsigs ▸ sig_strictMono.monotone hu
    have h1 : X u < 1 := by
      rw [hX, div_lt_one hα']
      linarith [sig_lt_one u]
    exact ⟨⟨div_nonneg (sub_nonneg.2 h0) hα'.le, h1.le⟩, h1⟩
  set Y : ℝ → ℝ := fun u => β + (1 - β) * R (X u) with hY
  have hR1 : R 1 = 1 := by
    rw [hRI 1 unitInterval.one_mem]
    exact congrArg Subtype.val ρ.map_top
  have hR0 : R 0 = 0 := by
    rw [hRI 0 unitInterval.zero_mem]
    exact congrArg Subtype.val ρ.map_bot
  have hY01 : ∀ u, s ≤ u → 0 < Y u ∧ Y u < 1 := by
    intro u hu
    obtain ⟨hm, hlt⟩ := hXI u hu
    have h0 : 0 ≤ R (X u) := by
      rw [hRI _ hm]
      exact (ρ _).2.1
    have h1 : R (X u) < 1 := by
      rw [hRI _ hm]
      have : ρ ⟨X u, hm⟩ < ρ ⊤ := ρ.lt_iff_lt.2 hlt
      rw [ρ.map_top] at this
      exact this
    refine ⟨?_, ?_⟩
    · have := mul_nonneg hβ'.le h0
      simp only [hY]
      linarith [hβ01.1]
    · have := mul_lt_mul_of_pos_left h1 hβ'
      simp only [hY]
      linarith
  set ψ : ℝ → ℝ := fun u => logit (Y u) with hψ
  have hsψ : ∀ u, s ≤ u → sig (ψ u) = Y u := fun u hu => sig_logit (hY01 u hu).1 (hY01 u hu).2
  have hsigc : Continuous sig := by
    unfold sig
    refine Real.continuous_exp.div (continuous_const.add Real.continuous_exp) fun u => ?_
    positivity
  have hXc : Continuous X := (hsigc.sub continuous_const).div_const _
  have hYc : Continuous Y := continuous_const.add (continuous_const.mul (hRc.comp hXc))
  refine ⟨ψ, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv huv
    refine sig_strictMono.lt_iff_lt.1 ?_
    rw [hsψ u hu, hsψ v hv]
    obtain ⟨hmu, -⟩ := hXI u hu
    obtain ⟨hmv, -⟩ := hXI v hv
    have : R (X u) < R (X v) := by
      rw [hRI _ hmu, hRI _ hmv]
      exact ρ.lt_iff_lt.2 (hXm huv)
    have := mul_lt_mul_of_pos_left this hβ'
    simp only [hY]
    linarith
  · have hY0 : ∀ u ∈ Ici s, Y u / (1 - Y u) ≠ 0 := fun u hu =>
      (div_pos (hY01 u hu).1 (sub_pos.2 (hY01 u hu).2)).ne'
    exact (hYc.continuousOn.div (continuousOn_const.sub hYc.continuousOn) fun u hu =>
      (sub_pos.2 (hY01 u hu).2).ne').log hY0
  · have h0 : X s = 0 := by simp only [hX, hsigs, sub_self, zero_div]
    show logit (Y s) = logit β
    simp only [hY, h0, hR0, mul_zero, add_zero]
  · intro u hu
    obtain ⟨hm, -⟩ := hXI u hu
    have h1 : α + (1 - α) * X u = sig u := by
      simp only [hX]
      field_simp
      ring
    have h2 := hkey ⟨X u, hm⟩
    rw [← hRI _ hm] at h2
    change g (α + (1 - α) * X u) = h (Y u) at h2
    rw [h1, ← hsψ u hu, hga, hhb] at h2
    exact (OnePoint.coe_injective h2).symm
  · have hsig1 : Tendsto sig atTop (𝓝 1) := by
      refine tendsto_order.2 ⟨fun l hl => ?_, fun m hm =>
        Eventually.of_forall fun u => (sig_lt_one u).trans hm⟩
      set c := max l (1 / 2) with hc
      have hc0 : 0 < (1 + c) / 2 := by
        have := le_max_right l (1 / 2)
        linarith
      have hc1 : (1 + c) / 2 < 1 := by
        have : c < 1 := max_lt hl (by norm_num)
        linarith
      filter_upwards [eventually_ge_atTop (logit ((1 + c) / 2))] with u hu
      have h1 := sig_strictMono.monotone hu
      rw [sig_logit hc0 hc1] at h1
      have : c < 1 := max_lt hl (by norm_num)
      have := le_max_left l (1 / 2)
      linarith
    have hX1 : Tendsto X atTop (𝓝 1) := by
      have := (hsig1.sub_const α).div_const (1 - α)
      rwa [div_self hα'.ne'] at this
    have hY1 : Tendsto Y atTop (𝓝 1) := by
      have h1 : Tendsto (fun u => R (X u)) atTop (𝓝 (R 1)) := (hRc.tendsto 1).comp hX1
      have := (h1.const_mul (1 - β)).const_add β
      rw [hR1, mul_one, add_sub_cancel] at this
      exact this
    refine tendsto_atTop.2 fun M => ?_
    filter_upwards [hY1.eventually_const_lt (sig_lt_one M), eventually_ge_atTop s] with u h1 h2
    refine sig_strictMono.le_iff_le.1 ?_
    rw [hsψ u h2]
    exact h1.le

/-- The first common tail of two tame passages from different homes, with its clock. -/
theorem isLeast_at {a b : Passage} (ha : Tame a) (hb : Tame b) {g h : ℝ → Sph}
    (hg : ContinuousOn g I) (hh : ContinuousOn h I)
    (hga : ∀ u, g (sig u) = pt (a.pos u)) (hhb : ∀ u, h (sig u) = pt (b.pos u))
    (hg1 : g 1 = pole) (hh1 : h 1 = pole) {z w : ℂ} (hzw : z ≠ w)
    (haz : Tendsto a.pos atBot (𝓝 z)) (hbw : Tendsto b.pos atBot (𝓝 w))
    (haw : ∀ u, a.pos u ≠ w) (hbz : ∀ v, b.pos v ≠ z)
    {φ χ : I ≃o I} (hφ : ∀ u : I, (Curve.ofFun g).run u = g (φ u))
    (hχ : ∀ u : I, (Curve.ofFun h).run u = h (χ u))
    (hne : (Curve.ofFun g).sameTail (Curve.ofFun h)) :
    ∃ r q : I, ∃ s t, (φ r : ℝ) = sig s ∧ (χ q : ℝ) = sig t ∧ Clk a b s t ∧
      (∀ s' t', Clk a b s' t' → s ≤ s' ∧ t ≤ t') ∧
      IsLeast ((Curve.ofFun g).tailPairs (Curve.ofFun h)) ((r : ℝ), (q : ℝ)) := by
  have hclk : ∀ p ∈ (Curve.ofFun g).tailPairs (Curve.ofFun h), ∃ r q : I, p = ((r : ℝ), (q : ℝ)) ∧
      Clk a b (logit (φ r)) (logit (χ q)) := by
    intro p hp
    refine ⟨⟨p.1, hp.1.1.le, hp.1.2.le⟩, ⟨p.2, hp.2.1.1.le, hp.2.1.2.le⟩, rfl, ?_⟩
    exact clk_of_tailPair ha hb hg hh hga hhb hφ hχ hp
  have hex : ∃ s t, Clk a b s t := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hne
    obtain ⟨r, q, -, h⟩ := hclk (x, y) ⟨hx, hy, hxy⟩
    exact ⟨_, _, h⟩
  obtain ⟨s₀, t₀, h0, hmin⟩ := exists_least_clk ha hb hzw haz hbw haw hbz hex
  obtain ⟨ψ, hm, hc, hs, he, htop⟩ := h0
  set r₀ : I := φ.symm ⟨sig s₀, (sig_pos s₀).le, (sig_lt_one s₀).le⟩ with hr
  set q₀ : I := χ.symm ⟨sig t₀, (sig_pos t₀).le, (sig_lt_one t₀).le⟩ with hq
  have hφr : (φ r₀ : ℝ) = sig s₀ := by rw [hr, φ.apply_symm_apply]
  have hχq : (χ q₀ : ℝ) = sig t₀ := by rw [hq, χ.apply_symm_apply]
  refine ⟨r₀, q₀, s₀, t₀, hφr, hχq, ⟨ψ, hm, hc, hs, he, htop⟩, hmin,
    tail_pair_of_clock ha hg hh hga hhb hg1 hh1 hm hc hs he htop hφ hχ hφr hχq, fun p hp => ?_⟩
  obtain ⟨r, q, rfl, hrq⟩ := hclk p hp
  obtain ⟨h1, h2⟩ := hmin _ _ hrq
  have hr01 := orderIso_inner φ (x := r) hp.1
  have hq01 := orderIso_inner χ (x := q) hp.2.1
  refine ⟨?_, ?_⟩
  · have h3 := sig_strictMono.monotone h1
    rw [sig_logit hr01.1 hr01.2, ← hφr] at h3
    exact φ.le_iff_le.1 h3
  · have h3 := sig_strictMono.monotone h2
    rw [sig_logit hq01.1 hq01.2, ← hχq] at h3
    exact χ.le_iff_le.1 h3

/-- **The merger of two tame passages from different homes is attained.** -/
theorem isLeast_merger {a b : Passage} (ha : Tame a) (hb : Tame b) {g h : ℝ → Sph}
    (hg : ContinuousOn g I) (hh : ContinuousOn h I)
    (hga : ∀ u, g (sig u) = pt (a.pos u)) (hhb : ∀ u, h (sig u) = pt (b.pos u))
    (hg1 : g 1 = pole) (hh1 : h 1 = pole) {z w : ℂ} (hzw : z ≠ w)
    (haz : Tendsto a.pos atBot (𝓝 z)) (hbw : Tendsto b.pos atBot (𝓝 w))
    (haw : ∀ u, a.pos u ≠ w) (hbz : ∀ v, b.pos v ≠ z)
    (hne : (Curve.ofFun g).sameTail (Curve.ofFun h)) :
    IsLeast ((Curve.ofFun g).tailPairs (Curve.ofFun h))
      ((Curve.ofFun g).merger (Curve.ofFun h)) := by
  unfold Curve.merger
  refine Classical.epsilon_spec (p := IsLeast ((Curve.ofFun g).tailPairs (Curve.ofFun h))) ?_
  obtain ⟨φ, hφ⟩ := run_param_of_noPause hg (noPause_of_sig ha hga)
  obtain ⟨χ, hχ⟩ := run_param_of_noPause hh (noPause_of_sig hb hhb)
  obtain ⟨r, q, -, -, -, -, -, -, hl⟩ :=
    isLeast_at ha hb hg hh hga hhb hg1 hh1 hzw haz hbw haw hbz hφ hχ hne
  exact ⟨_, hl⟩

/-! ### The rays of a sample -/

/-- A ray sample is, almost surely, a winding of a regular entrance ray, and its path is the
translated compactified path. -/
theorem ae_ray_rep {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {k θ : ℝ} (hk : flowing k)
    {b : Background} {h : Ω → Fld b.U} (hu : b.U = ⊤) {z : ℂ} {X : Ω → Ray}
    (hs : RaySample b (.flow k 0 0) P z θ h X) {Q : PlaneRay → Prop}
    (hQ : ∀ᵐ e ∂(Seed.flow k 0 0).rayLaw, Q e) :
    ∀ᵐ x ∂P, ∃ e : PlaneRay, Q e ∧ e.generated ∧ Tendsto e.η atTop (Bornology.cobounded ℂ) ∧
      N29_1.LogProps e ∧ Continuous e.tipLog ∧ (∃ i : ℤ, X x = (e.addIndex i).sequence) ∧
      Ray.limitPath ⊤ z (X x) = Curve.ofFun (fun t => translate z (pathFun e t)) := by
  obtain ⟨U, m, g⟩ := b
  subst hu
  set p : Seed := .flow k 0 0 with hpdef
  have hp : p.good := flow_good hk
  have hq : p.q < 4 := hk.2
  obtain ⟨-, -, hbr⟩ := hs
  change if (⊤ : Window) = ⊤ then _ else _ at hbr
  rw [if_pos rfl] at hbr
  obtain ⟨e, hl, ha⟩ := hbr
  have hE : IsEntrance p (entrance p) := Classical.epsilon_spec (n21_2 p hp).2
  have hadm : ∀ᵐ y ∂entrance p, y.1.admissible := hE.2.1.2.2.1
  have hsrc : ∀ᵐ y ∂p.rayLaw, Q y ∧ Tendsto y.η atTop (Bornology.cobounded ℂ) ∧
      N29_1.LogProps y ∧ Continuous y.tipLog := by
    filter_upwards [hQ, (n20_1 p.q p.ρ p.μ hp.1 hp.2).2, N29_1.ae_logProps hp hq,
      N29_1.ae_continuous_tipLog hp hq] with y h1 h2 h3 h4
    exact ⟨h1, N24_5.tendsto_cobounded_of_pt h2, h3, h4⟩
  have hent : ∀ᵐ y ∂entrance p, Q y.1 ∧ Tendsto y.1.η atTop (Bornology.cobounded ℂ) ∧
      N29_1.LogProps y.1 ∧ Continuous y.1.tipLog :=
    ae_of_ae_map measurable_fst.aemeasurable ((N24_5.map_fst_entrance hp).symm ▸ hsrc)
  have hall := hadm.and hent
  rw [← hl.2] at hall
  have hall' := ae_of_ae_map hl.1 hall
  filter_upwards [hall', ha] with x hx hax
  obtain ⟨i, -, hi⟩ := hax
  obtain ⟨hax', hQx, ht, hL, hc⟩ := hx
  have hgen : (e x).generated := fun T => (hax'.2 T).1
  have hcont : Continuous (e x).η := (N21_3.admissible_cont hax').1.2
  refine ⟨e x, hQx, hgen, ht, hL, hc, ⟨i, hi⟩, ?_⟩
  have htop : around ⊤ z = (⊤ : Window) := if_pos rfl
  have hgeo : Ray.geometry ⊤ z (X x) =
      fun n => ((e x).prefixTo ((e x).exitTime (exhauster ⊤ n))).map (translate z) := by
    funext n
    show (Ray.code (around ⊤ z) (X x) n).map (translate z) = _
    rw [htop, hi, N26_3.plane_paths hgen hcont i n]
    rfl
  have hd : directedLimit atTop (Ray.geometry ⊤ z (X x)) ((e x).path.map (translate z)) := by
    rw [hgeo]
    exact tendsto_map_prefix hgen ht (N5_2.continuous_translate z)
      (tendsto_exitTime hgen hcont (hgen 0).1)
  have hd' : directedLimit atTop (Ray.geometry ⊤ z (X x)) (Ray.limitPath ⊤ z (X x)) :=
    Classical.epsilon_spec (p := fun c => directedLimit atTop (Ray.geometry ⊤ z (X x)) c) ⟨_, hd⟩
  have heq : Ray.limitPath ⊤ z (X x) = (e x).path.map (translate z) := by
    refine eq_of_dist_eq_zero (le_antisymm ?_ dist_nonneg)
    have := Tendsto.add hd' hd
    rw [add_zero] at this
    exact ge_of_tendsto' this fun n => dist_triangle_left _ _ _
  have hcp := continuous_pathFun hgen ht
  rw [heq, path_eq, N5_2.map_ofFun hcp.continuousOn (N5_2.continuous_translate z)]
  rfl

/-- The passage of a sampled ray is the entrance ray moved to the seed. -/
theorem ray_passage {e : PlaneRay} (hg : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) (hL : N29_1.LogProps e)
    (hc : Continuous e.tipLog) {i : ℤ} {y : Ray} (hy : y = (e.addIndex i).sequence) (z : ℂ)
    (k θ : ℝ) :
    let a := Passage.ray ⊤ z y k θ
    a.pos = (fun t => e.η t + z) ∧ Tame a ∧ Tendsto a.pos atBot (𝓝 z) := by
  intro a
  set p := Seed.flow k 0 0 with hp
  set l := Passage.logLine ⊤ y p θ 0 with hl
  have he : N29_1.TipProps (e.addIndex i) := N29_1.tipProps_addIndex hL.toTipProps i
  have hlog : ∀ t, Ray.logPath ⊤ y t = deck i (e.tipLog t) := fun t => by
    rw [hy]
    exact N29_1.logPath_sequence hL.toTipProps i t
  have hexp : ∀ t, Complex.exp (e.tipLog t) = e.η t := fun t =>
    N29_1.exp_tipLog (hL.tip t) (hL.ne t)
  have hlI : l.I = univ := eq_univ_of_forall fun t => by
    show Ray.live ⊤ y t
    rw [hy]
    exact N29_1.live_sequence hL.toTipProps i t
  have hlpos : l.pos = fun t => deck 0 (Ray.logPath ⊤ y t) := rfl
  have hdeck : ∀ (j : ℤ) (w : ℂ), Complex.exp (deck j w) = Complex.exp w := fun j w => by
    unfold deck
    rw [Complex.exp_add]
    have : Complex.exp ((fullTurn : ℂ) * (j : ℂ) * Complex.I) = 1 := by
      have h2 : (fullTurn : ℂ) * (j : ℂ) * Complex.I = j * (2 * Real.pi * Complex.I) := by
        unfold fullTurn
        push_cast
        ring
      rw [h2]
      exact Complex.exp_int_mul_two_pi_mul_I j
    rw [this, mul_one]
  have ha : a = l.project z := by
    change (Passage.logLine (around ⊤ z) y p θ 0).project z = _
    rw [around_top]
  have hapos : a.pos = fun t => e.η t + z := by
    funext t
    rw [ha]
    change Complex.exp (l.pos t) + z = _
    rw [hlpos]
    simp only [hdeck, hlog, hexp]
  have hη : Continuous e.η := by
    have : e.η = fun t => Complex.exp (e.tipLog t) := funext fun t => (hexp t).symm
    rw [this]
    exact Complex.continuous_exp.comp hc
  have hre : ∀ t, (l.pos t).re = Real.log ‖e.η t‖ := fun t => by
    have h1 : ‖Complex.exp (l.pos t)‖ = ‖e.η t‖ := by
      rw [hlpos]
      simp only [hdeck, hlog, hexp]
    rw [← h1, Complex.norm_exp, Real.log_exp]
  have hzero : Tendsto e.η atBot (𝓝 0) := (hg 0).1
  have hline : N29_1.ProperLine l.pos := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hlpos]
      have : (fun t => deck 0 (Ray.logPath ⊤ y t)) = fun t => deck 0 (deck i (e.tipLog t)) := by
        funext t
        rw [hlog]
      rw [this]
      exact (hc.add continuous_const).add continuous_const
    · intro s t hst
      rw [hlpos] at hst
      simp only [hlog] at hst
      unfold deck at hst
      exact N29_1.injective_tipLog hL hc (add_right_cancel (add_right_cancel hst))
    · have h1 : Tendsto (fun t => ‖e.η t‖) atBot (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => ?_⟩
        · simpa using hzero.norm
        · exact norm_pos_iff.2 (hL.ne t)
      exact (Real.tendsto_log_nhdsGT_zero.comp h1).congr fun t => (hre t).symm
    · have h1 : Tendsto (fun t => ‖e.η t‖) atTop atTop := tendsto_norm_cobounded_atTop.comp ht
      exact (Real.tendsto_log_atTop.comp h1).congr fun t => (hre t).symm
  have haI : a.I = univ := by rw [ha]; exact hlI
  have harcs : ∀ s, a.localArc s := fun s => by
    rw [ha]
    exact N29_1.project_localArc_of_logSecants hlI hline rfl z s
  have hproper : Tendsto (fun t => ‖a.pos t‖) atTop atTop := by
    have h1 : Tendsto (fun t => ‖e.η t‖) atTop atTop := tendsto_norm_cobounded_atTop.comp ht
    refine tendsto_atTop_mono (fun t => ?_) (tendsto_atTop_add_const_right _ (-‖z‖) h1)
    rw [hapos]
    have := norm_sub_norm_le (e.η t) (-z)
    rw [norm_neg, sub_neg_eq_add] at this
    linarith
  have hcont : Continuous a.pos := by
    rw [hapos]
    exact hη.add continuous_const
  have hhome : Tendsto a.pos atBot (𝓝 z) := by
    rw [hapos]
    simpa using hzero.add_const z
  exact ⟨hapos, ⟨haI, hcont, harcs, hproper⟩, hhome⟩

/-- The paths of a sampled pair, read off the two passages. -/
structure PairRep (a b : Passage) (z w : ℂ) (c d : Curve) (g h : ℝ → Sph) : Prop where
  left : c = Curve.ofFun g
  right : d = Curve.ofFun h
  contg : ContinuousOn g I
  conth : ContinuousOn h I
  sigg : ∀ u, g (sig u) = pt (a.pos u)
  sigh : ∀ u, h (sig u) = pt (b.pos u)
  g0 : g 0 = pt z
  h0 : h 0 = pt w
  g1 : g 1 = pole
  h1 : h 1 = pole
  tamea : Tame a
  tameb : Tame b
  homea : Tendsto a.pos atBot (𝓝 z)
  homeb : Tendsto b.pos atBot (𝓝 w)
  missa : ∀ u, a.pos u ≠ w
  missb : ∀ v, b.pos v ≠ z

theorem ae_pair_rep (k θ : ℝ) (hk : flowing k)
    (hpol : ∀ y : ℂ, y ≠ 0 → ∀ᵐ e ∂(Seed.flow k 0 0).rayLaw, y ∉ range e.η) :
    PairAE k θ fun z w X Y =>
      ∃ g h : ℝ → Sph, PairRep (Passage.ray ⊤ z X k θ) (Passage.ray ⊤ w Y k θ) z w
        (Ray.limitPath ⊤ z X) (Ray.limitPath ⊤ w Y) g h := by
  intro Ω _ b P h _ hu _ _ z w X Y hzw hX hY
  have h1 := ae_ray_rep hk hu hX (hpol (w - z) (sub_ne_zero.2 hzw.symm))
  have h2 := ae_ray_rep hk hu hY (hpol (z - w) (sub_ne_zero.2 hzw))
  filter_upwards [h1, h2] with x hx hy
  obtain ⟨e, hQ, hg, ht, hL, hc, ⟨i, hi⟩, hlim⟩ := hx
  obtain ⟨f, hQ', hg', ht', hL', hc', ⟨j, hj⟩, hlim'⟩ := hy
  obtain ⟨hapos, ha, haz⟩ := ray_passage hg ht hL hc hi z k θ
  obtain ⟨hbpos, hb, hbw⟩ := ray_passage hg' ht' hL' hc' hj w k θ
  have end0 : ∀ (y : ℂ) (e' : PlaneRay), translate y (pathFun e' 0) = pt y := by
    intro y e'
    have : pathFun e' 0 = pt 0 := by
      unfold pathFun
      rw [if_pos le_rfl]
    rw [this]
    change pt (0 + y) = pt y
    rw [zero_add]
  have end1 : ∀ (y : ℂ) (e' : PlaneRay), translate y (pathFun e' 1) = pole := by
    intro y e'
    have : pathFun e' 1 = pole := by
      unfold pathFun
      rw [if_neg (by norm_num), if_neg (lt_irrefl _)]
    rw [this]
    rfl
  refine ⟨_, _, ⟨hlim, hlim',
    ((N5_2.continuous_translate z).comp (continuous_pathFun hg ht)).continuousOn,
    ((N5_2.continuous_translate w).comp (continuous_pathFun hg' ht')).continuousOn,
    fun u => ?_, fun u => ?_, end0 z e, end0 w f, end1 z e, end1 w f, ha, hb, haz, hbw,
    fun u h => ?_, fun v h => ?_⟩⟩
  · rw [hapos, pathFun_sig]
    rfl
  · rw [hbpos, pathFun_sig]
    rfl
  · rw [hapos] at h
    exact hQ ⟨u, eq_sub_of_add_eq h⟩
  · rw [hbpos] at h
    exact hQ' ⟨v, eq_sub_of_add_eq h⟩

/-- **Paths with a common tail have a first common tail** (IG 12082–90), given that rays do
not hit points. -/
theorem least_merger (k θ : ℝ) (hk : flowing k)
    (hpol : ∀ y : ℂ, y ≠ 0 → ∀ᵐ e ∂(Seed.flow k 0 0).rayLaw, y ∉ range e.η) :
    PairAE k θ fun z w X Y =>
      let c := Ray.limitPath ⊤ z X
      let d := Ray.limitPath ⊤ w Y
      c.sameTail d → IsLeast (c.tailPairs d) (c.merger d) := by
  intro Ω _ b P h hfit hu hp hh z w X Y hzw hX hY
  filter_upwards [ae_pair_rep k θ hk hpol b P h hfit hu hp hh z w X Y hzw hX hY] with x hx
  obtain ⟨g, h, R⟩ := hx
  intro c d hsame
  have hc0 : c = Curve.ofFun g := R.left
  have hd0 : d = Curve.ofFun h := R.right
  rw [hc0, hd0] at hsame ⊢
  exact isLeast_merger R.tamea R.tameb R.contg R.conth R.sigg R.sigh R.g1 R.h1 hzw R.homea
    R.homeb R.missa R.missb hsame

end IGBlueprint.Lib.N28_4
