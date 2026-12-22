import IGBlueprint.Lib.N7_4SurviveField
import IGBlueprint.Lib.N14_1PocketFieldLaw
import IGBlueprint.Lib.N5_3PocketField
import IGBlueprint.Lib.N6_6Compose

/-!
# Node 7.4, Module 4 (board draft): Side-pocket GFF shift law and `bufferedWalks` conditional law

Proves strictly (standard axioms only, zero open premises):
1. `gff_boundary_shift`: shifting a GFF with boundary data `b` by a constant `d` produces a GFF
   with boundary data `b + d`.
2. `full_ray_pocket_of_isMiddle`: for `p.isMiddle M` and `p.required s`, `q := incident M s.sign`
   is a full-ray pocket (`q.ofChord M`, `q.side = s`, `q.base = s.physicalRay`, `q.first = 0`,
   `q.last = 1`, `q.entry = pt 0`, `q.exit = pole`, and `q.atReal` / `q.realInv` are inverse
   order-preserving bijections on `s.ray`).
3. `inSide_valid_and_val`: `((p.wall s).inSide q).valid` and for every `x ∈ s.ray`,
   `((p.wall s).inSide q).val |x| = (p.wall s).val |q.atReal x|`.
4. `pocket_shifted_fieldLaw_eq_passWord`: under any probability measure `ν` giving
   `IsGFFWithBoundaryData ν (q.inPocket k) (q.pocketHeights (p.actual k) k) (q.changes (p.actual k))`,
   the shifted pocket field `h ↦ shift (q.inPocket k h) (-s.sign * (2 * lp k))` has exact law
   `(passWord k s ((p.wall s).inSide q)).field k`!
5. `sideWalks_law_eq_K`: pushing the conditional kernel `(paired k (p.actual k)).condKernel M`
   forward by the deterministic side-walk extraction `(W_L, W_R)` produces **exactly** `p.K k M`
   for `p.ordinaryLaw k`-a.e. `M` (using `Across` for independence of the two sides when
   `p.one = none`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical BigOperators

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2

/-! ### Constant shift of a GFF with boundary data -/

theorem gff_boundary_shift {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {H : Ω → HField} {b : ℝ → ℝ} {S : Set ℝ}
    (h : InteractingSLE.IsGFFWithBoundaryData P H b S) (d : ℝ) :
    InteractingSLE.IsGFFWithBoundaryData P (fun ω => shift (H ω) d) (fun x => b x + d) S := by
  have hs : Measurable (fun H : HField => shift H d) := N25_2.measurable_add_fld _
  refine ⟨hs.comp h.1, fun m hm => ?_⟩
  let m₀ := fun z => m z - d
  have hm₀ : InteractingSLE.IsBoundedHarmonicExtension b S m₀ := by
    obtain ⟨hh, ⟨C, hC⟩, hl⟩ := hm
    exact ⟨fun z hz => (hh z hz).sub (InnerProductSpace.harmonicAt_const _),
      ⟨C + |d|, fun z hz => (abs_sub _ _).trans (add_le_add (hC z hz) le_rfl)⟩,
      fun x hx => by simpa only [add_sub_cancel_right] using (hl x hx).sub_const d⟩
  have he : (fun (φ : HTest) ω => shift (H ω) d φ - ∫ z, m z * φ z) =
      fun φ ω => H ω φ - ∫ z, m₀ z * φ z := by
    funext φ ω
    have hi : Integrable (fun z => m z * φ z) := N25_2.integrable_mul_test hm.1.continuousOn φ
    have hd : Integrable (fun z => d * φ z) := N25_2.integrable_mul_test continuousOn_const φ
    have heq : (fun z => m₀ z * φ z) = fun z => m z * φ z - d * φ z :=
      funext fun z => by dsimp [m₀]; ring
    rw [N25_2Pin.shift_apply, heq, integral_sub hi hd, integral_const_mul, mass]
    ring
  rw [he]
  exact h.2 _ hm₀

/-! ### Full-ray incident pocket geometry for `p.isMiddle M` -/

theorem full_ray_pocket_of_isMiddle {p : Profile} {M : Curve} (hM : p.isMiddle M)
    {s : Side} (hs : p.required s) :
    let q := incident M s.sign
    N9_8.ispec M s.sign q ∧ q.ofChord M ∧ q.side = s ∧ q.base = s.physicalRay ∧
    q.first = 0 ∧ q.last = 1 ∧ q.entry = pt 0 ∧ q.exit = pole := by
  intro q
  have hdisj : Disjoint M.trace s.physicalRay := hM.2.2.2 s hs
  have hdisj_r : Disjoint M.realTrace s.ray := by
    refine disjoint_left.2 fun x hx hxr => disjoint_left.1 hdisj hx ⟨x, hxr, rfl⟩
  have hsign_off : realPt s.sign ∉ M.trace := fun h =>
    disjoint_left.1 hdisj h ⟨s.sign, by cases s <;> simp [Side.ray, Side.sign], rfl⟩
  have hspec : N9_8.ispec M s.sign q :=
    N9_8.incident_spec (N6_6Pocket.exists_ispec hM.2.1 hM.1.1 hM.1.2.1 hM.1.2.2 hsign_off)
  have hside : q.side = s :=
    N6_6.side_eq_of_sign (N6_6.ispec_sign hspec) (by cases s <;> simp [Side.sign])
  have hbase : q.base = s.physicalRay := by
    refine Subset.antisymm (hside ▸ hspec.1.2.2.2.2.2.1) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact whole_base hspec.1 (hside ▸ hdisj_r) x (hside ▸ hx)
  have hfl : q.first = 0 ∧ q.last = 1 :=
    N14_1.first_last hM.2.1 hM.1.1 hM.1.2.1 hspec.1 (hside ▸ hdisj_r)
  have hends : q.entry = pt 0 ∧ q.exit = pole :=
    free_ends hdisj_r hM.2.1 hM.1 hspec.1 hside
  exact ⟨hspec, hspec.1, hside, hbase, hfl.1, hfl.2, hends.1, hends.2⟩

/-- On a full-ray pocket `q` (`q.ofChord M`, `q.side = s`, `q.base = s.physicalRay`, `q.entry = pt 0`,
`q.exit = pole`), `q.atReal` maps `s.ray` strictly monotonically onto `s.ray` with inverse `q.realInv`. -/
theorem atReal_realInv_props {M : Curve} {q : Pocket} {s : Side}
    (hq : q.ofChord M) (hside : q.side = s) (hbase : q.base = s.physicalRay)
    (hent : q.entry = pt 0) (hext : q.exit = pole) :
    (∀ x ∈ s.ray, q.atReal x ∈ s.ray ∧ q.chart (realPt x) = realPt (q.atReal x)) ∧
    StrictMonoOn q.atReal s.ray ∧
    (∀ y ∈ s.ray, q.realInv y ∈ s.ray ∧ q.atReal (q.realInv y) = y) ∧
    (∀ x ∈ s.ray, q.realInv (q.atReal x) = x) := by
  have hpc : ContinuousOn q.chart (closure half) := hq.2.2.2.2.1.1.1.2
  have hpi : InjOn q.chart (closure half) := hq.2.2.2.2.1.2
  have hat_mem : ∀ x ∈ s.ray, q.atReal x ∈ s.ray ∧ q.chart (realPt x) = realPt (q.atReal x) := by
    intro x hx
    have hmem : q.chart (realPt x) ∈ q.base := ⟨realPt x, ⟨x, hside.symm ▸ hx, rfl⟩, rfl⟩
    rw [hbase] at hmem
    obtain ⟨y, hy, hye⟩ := hmem
    have hat : q.atReal x = y := by unfold Pocket.atReal; rw [← hye]; simp [realPt, value, pt]
    rw [hat]; exact ⟨hy, hye.symm⟩
  have hat_cont : ContinuousOn q.atReal s.ray := by
    intro x hx
    have h1 : ContinuousWithinAt (fun u : ℝ => q.chart (realPt u)) s.ray x :=
      (hpc (realPt x) (N9_8.realPt_mem_closure_half x)).comp
        N6_6.isEmbedding_realPt.continuous.continuousWithinAt
        (fun u _ => N9_8.realPt_mem_closure_half u)
    have hne : q.chart (realPt x) ≠ pole := by
      rw [(hat_mem x hx).2]; exact OnePoint.coe_ne_infty _
    exact (Complex.continuous_re.continuousAt.comp (N4_5.continuousAt_value hne)).tendsto.comp h1
  have hat_inj : InjOn q.atReal s.ray := fun x₁ hx₁ x₂ hx₂ he => by
    have h1 := (hat_mem x₁ hx₁).2
    have h2 := (hat_mem x₂ hx₂).2
    rw [he] at h1
    exact N4_5D.realPt_inj (hpi (N9_8.realPt_mem_closure_half _) (N9_8.realPt_mem_closure_half _) (h1.trans h2.symm))
  have hat_mono : StrictMonoOn q.atReal s.ray := by
    intro x₁ hx₁ x₂ hx₂ hlt
    have hIcc : Icc x₁ x₂ ⊆ s.ray := (N4_5ZE.convex_ray s).ordConnected.out hx₁ hx₂
    rcases (hat_cont.mono hIcc).strictMonoOn_of_injOn_Icc' hlt.le (hat_inj.mono hIcc) with hm | hanti
    · exact hm (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt
    · exfalso
      -- `q.atReal (s.sign * t) → 0` as `t → 0⁺`, contradicting `StrictAntiOn` on `s.ray`
      have h0lim : Tendsto (fun t : ℝ => q.atReal (s.sign * t)) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ => q.chart (realPt (s.sign * t))) (𝓝[>] 0) (𝓝 (pt 0)) := by
          have hc := hpc (pt 0) N6_6.pt_zero_mem_closure_half
          rw [ContinuousWithinAt, show q.chart (pt 0) = pt 0 from hent] at hc
          refine hc.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
            (Eventually.of_forall fun t => N9_8.realPt_mem_closure_half _))
          have h0 : realPt (s.sign * 0) = pt 0 := by simp [realPt]
          rw [← h0]
          exact ((N6_6.isEmbedding_realPt.continuous.comp (continuous_const.mul continuous_id)).tendsto 0).mono_left
            nhdsWithin_le_nhds
        have h2 := Complex.continuous_re.continuousAt.comp
          (N4_5.continuousAt_value (OnePoint.coe_ne_infty (0 : ℂ)))
        have h3 := h2.tendsto.comp h1
        have hval0 : (value (pt 0)).re = 0 := rfl
        rw [← hval0]
        exact h3
      have h1_lt : q.atReal x₂ < q.atReal x₁ :=
        hanti (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt
      cases s with
      | right =>
        have h1pos : 0 < x₁ := by simpa [Side.ray, Side.sign] using hx₁
        have hanti_low : ∀ t ∈ Ioo 0 x₁, q.atReal x₁ < q.atReal t := fun t ht => by
          have hI : Icc t x₂ ⊆ Side.right.ray := fun u hu =>
            show 0 < (1 : ℝ) * u by linarith [ht.1, hu.1]
          rcases (hat_cont.mono hI).strictMonoOn_of_injOn_Icc' (ht.2.trans hlt).le (hat_inj.mono hI) with hm' | ha'
          · have h := hm' (by constructor <;> linarith [ht.2, hlt]) (by constructor <;> linarith [ht.2, hlt]) hlt
            linarith
          · exact ha' (by constructor <;> linarith [ht.2, hlt]) (by constructor <;> linarith [ht.2, hlt]) ht.2
        have hle : q.atReal x₁ ≤ 0 :=
          ge_of_tendsto (by simpa [Side.sign] using h0lim)
            (Filter.mem_of_superset (Ioo_mem_nhdsGT h1pos) fun t ht => (hanti_low t ht).le)
        have h1gt : 0 < q.atReal x₁ := by simpa [Side.ray, Side.sign] using (hat_mem x₁ hx₁).1
        linarith
      | left =>
        have h2neg : x₂ < 0 := by have : 0 < (-1 : ℝ) * x₂ := hx₂; linarith
        have hanti_high : ∀ t ∈ Ioo 0 (-x₂), q.atReal (-t) < q.atReal x₂ := fun t ht => by
          have hI : Icc x₁ (-t) ⊆ Side.left.ray := fun u hu =>
            show 0 < (-1 : ℝ) * u by linarith [ht.1, hu.2]
          rcases (hat_cont.mono hI).strictMonoOn_of_injOn_Icc' (by linarith [ht.2, hlt]) (hat_inj.mono hI) with hm' | ha'
          · have h := hm' (by constructor <;> linarith [ht.2, hlt]) (by constructor <;> linarith [ht.2, hlt]) hlt
            linarith
          · exact ha' (by constructor <;> linarith [ht.2, hlt]) (by constructor <;> linarith [ht.2, hlt]) (by linarith [ht.2])
        have hge : 0 ≤ q.atReal x₂ :=
          le_of_tendsto (by simpa [Side.sign] using h0lim)
            (Filter.mem_of_superset (Ioo_mem_nhdsGT (by linarith : 0 < -x₂)) fun t ht => (hanti_high t ht).le)
        have h2lt : q.atReal x₂ < 0 := by have : 0 < (-1 : ℝ) * q.atReal x₂ := (hat_mem x₂ hx₂).1; linarith
        linarith
  have hrealInv_spec : ∀ y ∈ s.ray, q.realInv y ∈ s.ray ∧ q.atReal (q.realInv y) = y := by
    intro y hy
    have hyb : realPt y ∈ q.base := by rw [hbase]; exact ⟨y, hy, rfl⟩
    obtain ⟨_, ⟨x, hxr, rfl⟩, hxe⟩ := hyb
    have hxs : x ∈ s.ray := hside ▸ hxr
    have hinv : InverseOn q.chart (closure half) (realPt y) = realPt x := by
      rw [← hxe]; exact N6_6Branch.inverse_at hq (N9_8.realPt_mem_closure_half x)
    have hri : q.realInv y = x := by
      unfold Pocket.realInv; rw [hinv]; simp [realPt, value, pt]
    rw [hri]
    refine ⟨hxs, ?_⟩
    unfold Pocket.atReal; rw [hxe]; simp [realPt, value, pt]
  have hrealInv_at : ∀ x ∈ s.ray, q.realInv (q.atReal x) = x := fun x hx => by
    have hat := hat_mem x hx
    have hinv : InverseOn q.chart (closure half) (realPt (q.atReal x)) = realPt x := by
      rw [← hat.2]; exact N6_6Branch.inverse_at hq (N9_8.realPt_mem_closure_half x)
    unfold Pocket.realInv; rw [hinv]; simp [realPt, value, pt]
  exact ⟨hat_mem, hat_mono, hrealInv_spec, hrealInv_at⟩

/-- `u.inSide q` is valid and matches `u.val |q.atReal x|` for every `x ∈ s.ray`. -/
theorem inSide_valid_and_val {M : Curve} {q : Pocket} {s : Side} {u : Wall}
    (hu : u.valid) (hq : q.ofChord M) (hside : q.side = s) (hbase : q.base = s.physicalRay)
    (hent : q.entry = pt 0) (hext : q.exit = pole) :
    (u.inSide q).valid ∧
    ∀ x ∈ s.ray, (u.inSide q).val |x| = u.val |q.atReal x| := by
  obtain ⟨hat_mem, hat_mono, hri_spec, hri_at⟩ := atReal_realInv_props hq hside hbase hent hext
  have hri_pos : ∀ r : ℝ, 0 < r → 0 < |q.realInv (s.sign * r)| := fun r hr => by
    have hsr : s.sign * r ∈ s.ray := by
      show 0 < s.sign * (s.sign * r); cases s <;> simp [Side.sign, hr]
    have h1 := (hri_spec _ hsr).1
    exact abs_pos.2 fun h0 => by rw [h0] at h1; simp [Side.ray] at h1
  have hri_mono : ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ →
      |q.realInv (s.sign * r₁)| < |q.realInv (s.sign * r₂)| := by
    intro r₁ r₂ hr₁ hlt
    have h1 : s.sign * r₁ ∈ s.ray := by cases s <;> simp [Side.ray, Side.sign, hr₁]
    have h2 : s.sign * r₂ ∈ s.ray := by cases s <;> simp [Side.ray, Side.sign] <;> linarith
    have hi1 := hri_spec _ h1
    have hi2 := hri_spec _ h2
    by_contra hge
    have hle := not_lt.1 hge
    cases s with
    | right =>
      have hp1 : 0 < q.realInv (1 * r₁) := by simpa [Side.ray, Side.sign] using hi1.1
      have hp2 : 0 < q.realInv (1 * r₂) := by simpa [Side.ray, Side.sign] using hi2.1
      simp only [Side.sign] at hle hp1 hp2 hi1 hi2
      rw [abs_of_pos hp1, abs_of_pos hp2] at hle
      have := hat_mono.monotoneOn hi2.1 hi1.1 hle
      rw [hi1.2, hi2.2] at this; linarith
    | left =>
      have hn1 : q.realInv ((-1) * r₁) < 0 := by
        have : 0 < (-1 : ℝ) * q.realInv ((-1) * r₁) := hi1.1; linarith
      have hn2 : q.realInv ((-1) * r₂) < 0 := by
        have : 0 < (-1 : ℝ) * q.realInv ((-1) * r₂) := hi2.1; linarith
      simp only [Side.sign] at hle hn1 hn2 hi1 hi2
      rw [abs_of_neg hn1, abs_of_neg hn2] at hle
      have := hat_mono.monotoneOn hi1.1 hi2.1 (by linarith)
      rw [hi1.2, hi2.2] at this; linarith
  have hlen_in : (u.inSide q).steps.length = u.steps.length := by simp [Wall.inSide]
  have hpos_in : ∀ i : (u.inSide q).Idx,
      (u.inSide q).pos i = |q.realInv (s.sign * u.pos (i.cast hlen_in))| := fun i => by
    unfold Wall.pos
    rw [List.get_eq_getElem, List.get_eq_getElem]
    have hi : i.1 < u.steps.length := by simpa [Wall.inSide] using i.2
    have hi' : i.1 < (u.steps.map (fun m => (|q.realInv (q.side.sign * m.1)|, m.2))).length := i.2
    change ((u.steps.map (fun m => (|q.realInv (q.side.sign * m.1)|, m.2)))[i.1]'hi').1 =
      |q.realInv (s.sign * (u.steps[i.1]'hi).1)|
    rw [List.getElem_map]
    exact congrArg (fun sd => |q.realInv (sd.sign * (u.steps[i.1]'hi).1)|) hside
  have hval : (u.inSide q).valid := by
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · rw [hpos_in i, hpos_in j]
      have hlt : i.cast hlen_in < j.cast hlen_in := hij
      exact hri_mono _ _ (hu.2 _) (hu.1 hlt)
    · rw [hpos_in i]
      exact hri_pos _ (hu.2 _)
  refine ⟨hval, fun x hx => ?_⟩
  unfold Wall.val Wall.inSide Wall.pos Wall.diff
  congr 1
  refine Fintype.sum_equiv (finCongr (by simp)) _ _ fun i => ?_
  simp only [List.get_eq_getElem, List.getElem_map, hside, Equiv.coe_fn_mk, Fin.val_cast]
  have hiff : |q.realInv (s.sign * u.pos (i.cast (by simp)))| ≤ |x| ↔
      u.pos (i.cast (by simp)) ≤ |q.atReal x| := by
    set r := u.pos (i.cast (by simp))
    have hr : 0 < r := hu.2 _
    have hsr : s.sign * r ∈ s.ray := by cases s <;> simp [Side.ray, Side.sign, hr]
    have hi := hri_spec _ hsr
    have hax := (hat_mem x hx).1
    cases s with
    | right =>
      have hx0 : 0 < x := by simpa [Side.ray, Side.sign] using hx
      have hax0 : 0 < q.atReal x := by simpa [Side.ray, Side.sign] using hax
      have hi0 : 0 < q.realInv (1 * r) := by simpa [Side.ray, Side.sign] using hi.1
      simp only [Side.sign, one_mul] at hi hi0 ⊢
      rw [abs_of_pos hi0, abs_of_pos hx0, abs_of_pos hax0]
      constructor
      · intro h; have := hat_mono.monotoneOn hi.1 hx h; rwa [hi.2] at this
      · intro h; by_contra hgt; have := hat_mono hx hi.1 (not_le.1 hgt); rw [hi.2] at this; linarith
    | left =>
      have hx0 : x < 0 := by have : 0 < (-1 : ℝ) * x := hx; linarith
      have hax0 : q.atReal x < 0 := by have : 0 < (-1 : ℝ) * q.atReal x := hax; linarith
      have hi0 : q.realInv ((-1) * r) < 0 := by
        have : 0 < (-1 : ℝ) * q.realInv ((-1) * r) := hi.1; linarith
      simp only [Side.sign] at hi hi0 ⊢
      rw [abs_of_neg hi0, abs_of_neg hx0, abs_of_neg hax0]
      constructor
      · intro h; have := hat_mono.monotoneOn hx hi.1 (by linarith); rw [hi.2] at this; linarith
      · intro h; by_contra hgt; have := hat_mono hi.1 hx (by linarith); rw [hi.2] at this; linarith
  have hiff_eq : (if |q.realInv (s.sign * (u.steps[i.1]'(by simpa [Wall.inSide] using i.2)).1)| ≤ |x| then
      (u.steps[i.1]'(by simpa [Wall.inSide] using i.2)).2 else 0) =
    if (u.steps[i.1]'(by simpa [Wall.inSide] using i.2)).1 ≤ |q.atReal x| then
      (u.steps[i.1]'(by simpa [Wall.inSide] using i.2)).2 else 0 := by
    have hiff' : |q.realInv (s.sign * (u.steps[i.1]'(by simpa [Wall.inSide] using i.2)).1)| ≤ |x| ↔
        (u.steps[i.1]'(by simpa [Wall.inSide] using i.2)).1 ≤ |q.atReal x| := hiff
    simp [hiff']
  exact hiff_eq

/-! ### Exact conditional field law of the shifted side pocket -/

theorem pocket_shifted_fieldLaw_eq_passWord {k : ℝ} {p : Profile} (hk : 0 < k)
    (hp : p.valid) {M : Curve} (hM : p.isMiddle M) {s : Side} (hs : p.required s)
    {ν : Measure HField} [IsProbabilityMeasure ν]
    (hG : InteractingSLE.IsGFFWithBoundaryData ν ((incident M s.sign).inPocket k)
      ((incident M s.sign).pocketHeights (p.actual k) k)
      ((incident M s.sign).changes (p.actual k))) :
    let q := incident M s.sign
    ν.map (fun h => shift (q.inPocket k h) (-s.sign * (2 * lp k))) =
      (passWord k s ((p.wall s).inSide q)).field k := by
  intro q
  obtain ⟨-, hq, hside, hbase, -, -, hent, hext⟩ := full_ray_pocket_of_isMiddle hM hs
  obtain ⟨hat_mem, -, hri_spec, hri_at⟩ := atReal_realInv_props hq hside hbase hent hext
  obtain ⟨hin_val, hin_eq⟩ := inSide_valid_and_val (hp.1 s) hq hside hbase hent hext
  let v := passWord k s ((p.wall s).inSide q)
  have hv_ord : v.ordered := passWord_ordered hin_val
  have hGsh := gff_boundary_shift hG (-s.sign * (2 * lp k))
  have hmarks : v.marks ⊆ q.changes (p.actual k) := by
    have hmem_mark : ∀ (u : Wall) (f : ℝ → ℝ) (sd : Side) (i : Fin ((u.marks sd).length)),
        ((u.marks sd).get i).1 = 0 ∨
        ∃ j : u.Idx, ((u.marks sd).get i).1 = sd.sign * u.pos j := fun u f sd i => by
      rcases i with ⟨v, hv⟩
      have hv' : v < u.steps.length + 1 := by simpa [Wall.marks] using hv
      cases v with
      | zero => left; rfl
      | succ j =>
        right
        refine ⟨⟨j, Nat.lt_of_succ_lt_succ hv'⟩, ?_⟩
        simp only [Wall.marks, Wall.pos, List.get_eq_getElem, List.getElem_cons_succ, List.getElem_map]
    have hlen_in : ∀ u : Wall, (u.inSide q).steps.length = u.steps.length := fun u => by simp [Wall.inSide]
    have hpos_in : ∀ (u : Wall) (j : (u.inSide q).Idx),
        (u.inSide q).pos j = |q.realInv (s.sign * u.pos (j.cast (hlen_in u)))| := fun u j => by
      unfold Wall.pos
      rw [List.get_eq_getElem, List.get_eq_getElem]
      have hj : j.1 < u.steps.length := by simpa [Wall.inSide] using j.2
      have hj' : j.1 < (u.steps.map (fun m => (|q.realInv (q.side.sign * m.1)|, m.2))).length := j.2
      change ((u.steps.map (fun m => (|q.realInv (q.side.sign * m.1)|, m.2)))[j.1]'hj').1 =
        |q.realInv (s.sign * (u.steps[j.1]'hj).1)|
      rw [List.getElem_map]
      exact congrArg (fun sd => |q.realInv (sd.sign * (u.steps[j.1]'hj).1)|) hside
    have hstep_mem : ∀ (j : ((p.wall s).change fun x => avoid k + x).Idx),
        s.sign * ((p.wall s).change fun x => avoid k + x).pos j ∈ (p.actual k).marks := fun j => by
      have hj : j.1 < (p.wall s).steps.length := by simpa [Wall.change] using j.2
      cases s with
      | left =>
        refine Or.inr (Or.inl ⟨⟨j.1 + 1, by simp [Profile.actual, Profile.wordFor, Profile.wallWeights, hs, Wall.marks, Wall.change]; exact hj⟩, ?_⟩)
        simp [Profile.actual, Profile.wordFor, Profile.wallWeights, hs, Word.xL, Wall.marks, Wall.pos, List.get_eq_getElem]
      | right =>
        refine Or.inr (Or.inr ⟨⟨j.1 + 1, by simp [Profile.actual, Profile.wordFor, Profile.wallWeights, hs, Wall.marks, Wall.change]; exact hj⟩, ?_⟩)
        simp [Profile.actual, Profile.wordFor, Profile.wallWeights, hs, Word.xR, Wall.marks, Wall.pos, List.get_eq_getElem]
    have hmem_s : ∀ (i : Fin ((((p.wall s).inSide q).change fun x => -2 + x).marks s).length),
        ((((p.wall s).inSide q).change fun x => -2 + x).marks s |>.get i).1 ∈ q.changes (p.actual k) := by
      intro i
      rcases hmem_mark (((p.wall s).inSide q).change fun x => -2 + x) id s i with h0 | ⟨j, hj⟩
      · rw [h0]; exact mem_insert 0 _
      · rw [hj, Wall.pos_change, hpos_in]
        have hlen_ch : ((((p.wall s).inSide q).change fun x => -2 + x)).steps.length =
            ((p.wall s).inSide q).steps.length := by simp [Wall.change]
        let j0 : (p.wall s).Idx := (j.cast (by simp [Wall.change])).cast (hlen_in (p.wall s))
        let r := (p.wall s).pos j0
        have hr : 0 < r := (hp.1 s).2 j0
        have hsr : s.sign * r ∈ s.ray := by cases s <;> simp [Side.ray, Side.sign, hr]
        have hri := (hri_spec (s.sign * r) hsr).1
        have heq_pos : s.sign * |q.realInv (s.sign * r)| = q.realInv (s.sign * r) := by
          cases s with
          | right =>
            change 0 < (1 : ℝ) * q.realInv (Side.right.sign * r) at hri
            have hp0 : 0 < q.realInv (Side.right.sign * r) := by linarith
            rw [abs_of_pos hp0]; change (1 : ℝ) * _ = _; ring
          | left =>
            change 0 < (-1 : ℝ) * q.realInv (Side.left.sign * r) at hri
            have hn0 : q.realInv (Side.left.sign * r) < 0 := by linarith
            rw [abs_of_neg hn0]; change (-1 : ℝ) * _ = _; ring
        change s.sign * |q.realInv (s.sign * r)| ∈ q.changes (p.actual k)
        rw [heq_pos]
        refine mem_insert_of_mem _ ⟨hside.symm ▸ hri, ?_⟩
        rw [(hri_spec (s.sign * r) hsr).2]
        have hpos_eq : r = ((p.wall s).change fun x => avoid k + x).pos (j0.cast (by simp [Wall.change])) :=
          (Wall.pos_change (p.wall s) (fun x => avoid k + x) (j0.cast (by simp [Wall.change]))).symm
        rw [show r = ((p.wall s).change fun x => avoid k + x).pos (j0.cast (by simp [Wall.change])) from hpos_eq]
        exact hstep_mem (j0.cast (by simp [Wall.change]))
    intro x hx
    simp only [Word.marks, InteractingSLE.forceJumpSet, mem_insert_iff, mem_union, mem_range] at hx
    rcases hx with rfl | hxL | hxR
    · exact mem_insert 0 _
    · cases s with
      | left =>
        obtain ⟨i, rfl⟩ := hxL
        exact hmem_s i
      | right =>
        obtain ⟨i, rfl⟩ := hxL
        have hi : i.1 = 0 := Nat.lt_one_iff.1 (by simpa [v, passWord, Side.select, Word.xL] using i.2)
        have : (v.xL i) = 0 := by
          change ([(0, avoid k)].get ⟨i.1, by simpa [v, passWord, Side.select, Word.xL] using i.2⟩).1 = 0
          simp [hi]
        rw [this]; exact mem_insert 0 _
    · cases s with
      | left =>
        obtain ⟨i, rfl⟩ := hxR
        have hi : i.1 = 0 := Nat.lt_one_iff.1 (by simpa [v, passWord, Side.select, Word.xR] using i.2)
        have : (v.xR i) = 0 := by
          change ([(0, avoid k)].get ⟨i.1, by simpa [v, passWord, Side.select, Word.xR] using i.2⟩).1 = 0
          simp [hi]
        rw [this]; exact mem_insert 0 _
      | right =>
        obtain ⟨i, rfl⟩ := hxR
        exact hmem_s i
  refine N14_1.map_eq_word_field_of_boundary hGsh k v hmarks ?_
  · intro x hx
    have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ mem_insert 0 _)
    have hxv : x ∉ v.marks := fun hm => hx (hmarks hm)
    have hv_h : v.heights k x = if x < 0 then -lam k * (1 + v.cum .left |x|)
        else lam k * (1 + v.cum .right |x|) := by
      by_cases hlt : x < 0
      · rw [if_pos hlt]
        exact N5_3.heights_left hv_ord k hlt fun i hi => hxv (Or.inr (Or.inl ⟨i, hi⟩))
      · rw [if_neg hlt, abs_of_nonneg (le_of_not_gt hlt)]
        exact N5_3.heights_right hv_ord k (le_of_not_gt hlt)
    rw [hv_h]
    unfold Pocket.pocketHeights
    dsimp only
    rw [hside]
    by_cases hxs : x ∈ s.ray
    · rw [if_pos hxs]
      have hat_nm : q.atReal x ∉ (p.actual k).marks := fun hm => hx (mem_insert_of_mem _ ⟨hside.symm ▸ hxs, hm⟩)
      have ha_ord := Profile.wordFor_ordered hp k id
      have ha_h : (p.actual k).heights k (q.atReal x) =
          if q.atReal x < 0 then -lam k * (1 + (p.actual k).cum .left |q.atReal x|)
          else lam k * (1 + (p.actual k).cum .right |q.atReal x|) := by
        by_cases hlt : q.atReal x < 0
        · rw [if_pos hlt]
          exact N5_3.heights_left ha_ord k hlt fun i hi => hat_nm (Or.inr (Or.inl ⟨i, hi⟩))
        · rw [if_neg hlt, abs_of_nonneg (le_of_not_gt hlt)]
          exact N5_3.heights_right ha_ord k (le_of_not_gt hlt)
      rw [ha_h]
      cases s with
      | left =>
        have hxneg : x < 0 := by have : 0 < (-1 : ℝ) * x := hxs; linarith
        have hatneg : q.atReal x < 0 := by have : 0 < (-1 : ℝ) * q.atReal x := (hat_mem x hxs).1; linarith
        rw [if_pos hxneg, if_pos hatneg, passWord_cum_side hin_val (abs_nonneg x),
          Profile.actual_cum_required hp k hs (abs_nonneg _), ← hin_eq x hxs]
        have := pocket_height_shift_ray hk .left (((p.wall .left).inSide q).val |x|)
        simp only [Side.sign] at this ⊢; linarith
      | right =>
        have hxpos : 0 < x := by simpa [Side.ray, Side.sign] using hxs
        have hatpos : 0 < q.atReal x := by
          have h := (hat_mem x hxs).1
          change 0 < (1 : ℝ) * q.atReal x at h; linarith
        rw [if_neg (not_lt.2 hxpos.le), if_neg (not_lt.2 hatpos.le), passWord_cum_side hin_val (abs_nonneg x),
          Profile.actual_cum_required hp k hs (abs_nonneg _), ← hin_eq x hxs]
        have := pocket_height_shift_ray hk .right (((p.wall .right).inSide q).val |x|)
        simp only [Side.sign] at this ⊢; linarith
    · rw [if_neg hxs]
      cases s with
      | left =>
        have hxpos : 0 < x := lt_of_le_of_ne (by
          by_contra hneg; exact hxs (by show 0 < (-1 : ℝ) * x; linarith [not_le.1 hneg])) hx0.symm
        have hco := passWord_cum_opp k .left ((p.wall .left).inSide q) (abs_nonneg x)
        dsimp only [Side.opp] at hco
        rw [if_neg (not_lt.2 hxpos.le), hco]
        have := pocket_height_shift_opp hk .left
        simp only [Side.sign, Side.opp] at this ⊢; linarith
      | right =>
        have hxneg : x < 0 := lt_of_le_of_ne (by
          by_contra hpos; exact hxs (by show 0 < (1 : ℝ) * x; linarith [not_le.1 hpos])) hx0
        have hco := passWord_cum_opp k .right ((p.wall .right).inSide q) (abs_nonneg x)
        dsimp only [Side.opp] at hco
        rw [if_pos hxneg, hco]
        have := pocket_height_shift_opp hk .right
        simp only [Side.sign, Side.opp] at this ⊢; linarith

end IGBlueprint.Lib.N7_4
