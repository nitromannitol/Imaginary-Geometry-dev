import IGBlueprint.Lib.N27_1FinSecant
import IGBlueprint.Lib.N28_2FinCo
import IGBlueprint.Meetings

/-! Two projected simple log paths with offsets which differ: at every contact of their log paths
the meeting rule holds and no common arc leaves either way. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.P11Bounce

open IGBlueprint IGBlueprint.Lib.N27_1Fin IGBlueprint.Lib.N28_2Fin

/-- The passage of a simple log path, projected about `z`. -/
def shade (I : Set ℝ) (v : ℝ → ℂ) (o : ℝ) (z : ℂ) : Passage :=
  (⟨I, v, logSecants I v, o⟩ : Passage).project z

variable {I J : Set ℝ} {v w : ℝ → ℂ} {oa oc k s t : ℝ} {z : ℂ} {σ : ℝ → ℝ}

/-- On a simple log path the times up to `t` are read back continuously. -/
theorem back_closed (hw : LogArc J w) (ht : t ∈ J) {ι : Type*} {l : Filter ι} [l.NeBot]
    {y : ι → ℝ} (hy : ∀ᶠ i in l, y i ≤ t) {p : ℂ} (h : Tendsto (fun i => w (y i)) l (𝓝 p)) :
    ∃ y0 ≤ t, w y0 = p ∧ Tendsto y l (𝓝 y0) := by
  obtain ⟨m, hm⟩ : ∃ m, ∀ r ≤ m, (w r).re < p.re - 1 := by
    have := hw.far.eventually (eventually_le_atBot (p.re - 2))
    obtain ⟨m, hm⟩ := eventually_atBot.1 this
    refine ⟨m, fun r hr => ?_⟩
    have h1 : (w r).re ≤ p.re - 2 := hm r hr
    linarith
  have hb : ∀ᶠ i in l, y i ∈ Icc m t := by
    have h1 : ∀ᶠ i in l, p.re - 1 < (w (y i)).re :=
      ((Complex.continuous_re.tendsto p).comp h).eventually (lt_mem_nhds (by linarith))
    filter_upwards [hy, h1] with i hi h2
    refine ⟨?_, hi⟩
    by_contra hc
    exact absurd (hm _ (not_le.1 hc).le) (not_lt.2 h2.le)
  have hsub : Icc m t ⊆ J := fun r hr => hw.low t ht hr.2
  -- every cluster point is the one preimage of `p`
  have key : ∀ y0, MapClusterPt y0 l y → y0 ∈ Icc m t ∧ w y0 = p := by
    intro y0 hc
    have h0 : y0 ∈ Icc m t :=
      isClosed_Icc.mem_of_frequently_of_tendsto (b := 𝓝 y0 ⊓ map y l)
        (f := id) (by
          have : NeBot (𝓝 y0 ⊓ map y l) := hc
          exact (show ∀ᶠ r in 𝓝 y0 ⊓ map y l, r ∈ Icc m t from
            (le_principal_iff.1 (inf_le_right.trans (le_principal_iff.2 hb)))).frequently)
        (tendsto_id'.2 inf_le_left)
    refine ⟨h0, ?_⟩
    have hne : NeBot (l ⊓ comap y (𝓝 y0)) := by
      have : NeBot (𝓝 y0 ⊓ map y l) := hc
      rw [inf_comm, ← map_neBot_iff y, Filter.push_pull']
      exact this
    have h1 : Tendsto (fun i => w (y i)) (l ⊓ comap y (𝓝 y0)) (𝓝 (w y0)) := by
      have hca : ContinuousAt w y0 := hw.cont.continuousAt (hw.op.mem_nhds (hsub h0))
      exact hca.tendsto.comp (tendsto_comap.mono_left inf_le_right)
    exact tendsto_nhds_unique h1 (h.mono_left inf_le_left)
  obtain ⟨y0, _, hy0⟩ := isCompact_Icc.exists_mapClusterPt
    (le_principal_iff.2 (mem_map.2 hb) : map y l ≤ 𝓟 (Icc m t))
  obtain ⟨h0, e0⟩ := key y0 hy0
  refine ⟨y0, h0.2, e0, ?_⟩
  refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt hb fun y1 _ h1 => ?_
  obtain ⟨h1m, e1⟩ := key y1 h1
  exact hw.inj (hsub h1m) (hsub h0) (e1.trans e0.symm)

theorem shade_pos (x : ℝ) : (shade I v oa z).pos x = Complex.exp (v x) + z := rfl

/-- A continuous function whose values are whole turns and which vanishes somewhere vanishes. -/
theorem turns_zero {X : Type*} [TopologicalSpace X] {A : Set X} (hA : IsPreconnected A)
    {g : X → ℝ} (hg : ContinuousOn g A) (hint : ∀ p ∈ A, ∃ n : ℤ, g p = n * (2 * π)) {p0 : X}
    (h0 : p0 ∈ A) (e0 : g p0 = 0) : ∀ p ∈ A, g p = 0 := by
  intro p hp
  obtain ⟨n, hn⟩ := hint p hp
  have no : ∀ q ∈ A, g q ≠ π ∧ g q ≠ -π := by
    intro q hq
    obtain ⟨m, hm⟩ := hint q hq
    constructor <;> intro e
    · have : (2 * m : ℝ) = 1 := by
        have := hm.symm.trans e
        have h2 : (2 * m : ℝ) * π = 1 * π := by linarith
        exact mul_right_cancel₀ Real.pi_ne_zero h2
      have : 2 * m = 1 := by exact_mod_cast this
      omega
    · have : (2 * m : ℝ) = -1 := by
        have := hm.symm.trans e
        have h2 : (2 * m : ℝ) * π = -1 * π := by linarith
        exact mul_right_cancel₀ Real.pi_ne_zero h2
      have : 2 * m = -1 := by exact_mod_cast this
      omega
  rcases lt_trichotomy n 0 with h | h | h
  · have h1 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
    have : -π ∈ Icc (g p) (g p0) := by
      rw [e0, hn]; exact ⟨by nlinarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    obtain ⟨q, hq, e⟩ := hA.intermediate_value hp h0 hg this
    exact absurd e (no q hq).2
  · rw [hn, h]; simp
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast h
    have : π ∈ Icc (g p0) (g p) := by
      rw [e0, hn]; exact ⟨Real.pi_pos.le, by nlinarith [Real.pi_pos]⟩
    obtain ⟨q, hq, e⟩ := hA.intermediate_value h0 hp hg this
    exact absurd e (no q hq).1

theorem shade_cont (hv : LogArc I v) {u : ℝ} (hu : u ∈ I) (r : ℝ) :
    ContinuousOn (shade I v oa z).pos (Icc r u) :=
  (((Complex.continuous_exp.comp_continuousOn hv.cont).add continuousOn_const).mono
    fun _ h => hv.low u hu h.2 : ContinuousOn (fun x => Complex.exp (v x) + z) (Icc r u))

/-- **A common incoming piece is read in the log plane.** -/
theorem in_follow (hv : LogArc I v) (hw : LogArc J w)
    (La : ∀ s ∈ I, (shade I v oa z).localArc s) (Lc : ∀ t ∈ J, (shade J w oc z).localArc t)
    (hs : s ∈ I) (ht : t ∈ J) (h0 : v s = w t)
    (h : (shade I v oa z).sameIn (shade J w oc z) s t) :
    ∃ δ > 0, ∀ x ∈ Icc (s - δ) s, ∃ y ∈ J, y ≤ t ∧ w y = v x := by
  obtain ⟨u, _, q, _, hus, hqt, hp⟩ := h
  have ca := shade_cont (oa := oa) (z := z) hv hs u
  have cc := shade_cont (oa := oc) (z := z) hw ht q
  have h1 := arc_neg hus.le hqt.le ca cc (by rw [← piece_arc, ← piece_arc]; exact hp)
  have hst : (shade I v oa z).pos s = (shade J w oc z).pos t := by rw [shade_pos, shade_pos, h0]
  obtain ⟨u', hu', τ, hτ0, hτ1, hF⟩ := fol_of_arc (locArc_of (La s hs)).neg
    (locArc_of (Lc t ht)).neg (s := -s) (t := -t) (by simpa [neg] using hst) (neg_lt_neg hus)
    (neg_lt_neg hqt) (contOn_neg ca) (contOn_neg cc) h1
  have hsu : -u' < s := by have := hu'.1; linarith
  refine ⟨s - -u', sub_pos.2 hsu, ?_⟩
  set σ : ℝ → ℝ := fun x => -τ (-x) with hσ
  have hmem : ∀ x ∈ Icc (-u') s, -x ∈ Icc (-s) u' := fun x hx =>
    ⟨neg_le_neg hx.2, by have := neg_le_neg hx.1; linarith⟩
  have hσle : ∀ x ∈ Icc (-u') s, σ x ≤ t := by
    intro x hx
    have := (hF.maps (hmem x hx)).1
    simp only [hσ]; rw [hτ0] at this; linarith
  have hσJ : ∀ x ∈ Icc (-u') s, σ x ∈ J := fun x hx => hw.low t ht (hσle x hx)
  have hcont : ContinuousOn σ (Icc (-u') s) :=
    (hF.cont.comp continuousOn_neg fun x hx => hmem x hx).neg
  have hpos : ∀ x ∈ Icc (-u') s, Complex.exp (w (σ x)) = Complex.exp (v x) := by
    intro x hx
    have := hF.pos (-x) (hmem x hx)
    simp only [neg, neg_neg, shade_pos] at this
    exact add_right_cancel this
  have hI : Icc (-u') s ⊆ I := fun x hx => hv.low s hs hx.2
  set f : ℝ → ℂ := fun x => w (σ x) - v x with hf
  have hfc : ContinuousOn f (Icc (-u') s) :=
    (hw.cont.comp hcont hσJ).sub (hv.cont.mono hI)
  have hfe : ∀ x ∈ Icc (-u') s, ∃ n : ℤ, f x = n * (2 * π * Complex.I) := by
    intro x hx
    refine Complex.exp_eq_one_iff.1 ?_
    rw [hf]; simp only [Complex.exp_sub, hpos x hx, div_self (Complex.exp_ne_zero _)]
  have hσs : σ s = t := by simp [hσ, hτ0]
  have hzero := turns_zero isPreconnected_Icc (Complex.continuous_im.comp_continuousOn hfc)
    (fun x hx => by
      obtain ⟨n, hn⟩ := hfe x hx
      exact ⟨n, by simp [hn]⟩)
    (right_mem_Icc.2 hsu.le) (by simp [hf, hσs, h0])
  intro x hx
  have hx' : x ∈ Icc (-u') s := ⟨by have := hx.1; linarith, hx.2⟩
  refine ⟨σ x, hσJ x hx', hσle x hx', ?_⟩
  have hz := hzero x hx'
  obtain ⟨n, hn⟩ := hfe x hx'
  have : (n : ℝ) * (2 * π) = 0 := by simpa [hn] using hz
  have hn0 : n = 0 := by
    have := (mul_eq_zero.1 this).resolve_right (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    exact_mod_cast this
  rw [hn0] at hn
  simpa [hf, sub_eq_zero] using hn

/-- The follow of a whole stretch is continuous and increasing. -/
theorem follow_of_all (hv : LogArc I v) (hw : LogArc J w) (hs : s ∈ I) (ht : t ∈ J)
    (h0 : v s = w t) {m : ℝ} (hms : m < s) {σ : ℝ → ℝ}
    (h : ∀ x ∈ Icc m s, σ x ≤ t ∧ w (σ x) = v x) :
    ContinuousOn σ (Icc m s) ∧ StrictMonoOn σ (Icc m s) ∧ σ s = t := by
  have hI : Icc m s ⊆ I := fun x hx => hv.low s hs hx.2
  have hJ : ∀ x ∈ Icc m s, σ x ∈ J := fun x hx => hw.low t ht (h x hx).1
  have hσs : σ s = t := by
    have hm := right_mem_Icc.2 hms.le
    exact hw.inj (hJ s hm) ht ((h s hm).2.trans h0)
  have hcont : ContinuousOn σ (Icc m s) := by
    intro x hx
    have hne : (𝓝[Icc m s] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (subset_closure hx)
    have hlim : Tendsto (fun r => w (σ r)) (𝓝[Icc m s] x) (𝓝 (v x)) := by
      have : Tendsto v (𝓝[Icc m s] x) (𝓝 (v x)) := (hv.cont.mono hI) x hx
      refine this.congr' (eventually_mem_nhdsWithin.mono fun r hr => (h r hr).2.symm)
    obtain ⟨y0, hy0, e0, hy⟩ := back_closed hw ht (y := σ)
      (eventually_mem_nhdsWithin.mono fun r hr => (h r hr).1) hlim
    have : y0 = σ x := hw.inj (hw.low t ht hy0) (hJ x hx) (e0.trans (h x hx).2.symm)
    rw [this] at hy
    exact hy
  refine ⟨hcont, ?_, hσs⟩
  refine hcont.strictMonoOn_of_injOn_Icc hms.le ?_ fun x hx y hy e => ?_
  · rw [hσs]; exact (h m (left_mem_Icc.2 hms.le)).1
  · refine hv.inj (hI hx) (hI hy) ?_
    rw [← (h x hx).2, ← (h y hy).2, e]

/-- At a contact which is not a common incoming one the rule keeps the two lines apart
behind the contact: no common outgoing arc. -/
theorem not_sameOut_of_rule {a c : Passage} {k s t D : ℝ} (hD : D ≠ 0)
    (hr : a.rule c k s t) (hx : ∀ e, ¬ a.crossesAt c s t e)
    (hd : ∀ e d, a.signed c k s t e d → d = D) : ¬ a.sameOut c s t := by
  obtain ⟨e, d, h⟩ := hr.1
  have h2 := hr.2.1 e d h
  dsimp only at h2
  obtain ⟨_, _, hneg, _, hpos⟩ := h2
  have hΔ : e.sign * d ≠ 0 := by
    rw [hd e d h]; exact mul_ne_zero (by cases e <;> simp [Side.sign]) hD
  have : 0 < e.sign * d :=
    lt_of_le_of_ne (not_lt.1 fun hc => hx e (hneg.1 hc)) hΔ.symm
  obtain ⟨N, hN, V, hV, hno⟩ := (hpos.1 this).2
  exact hno s (mem_of_mem_nhds hN) t (mem_of_mem_nhds hV)

/-- **No common incoming piece.** -/
theorem not_sameIn (hv : LogArc I v) (hw : LogArc J w)
    (La : ∀ s ∈ I, (shade I v oa z).localArc s) (Lc : ∀ t ∈ J, (shade J w oc z).localArc t)
    (hD : oc - oa ≠ 0)
    (M : ∀ s ∈ I, ∀ t ∈ J, v s = w t →
      ((shade I v oa z).sameIn (shade J w oc z) s t →
          (shade I v oa z).matchedIn (shade J w oc z) k s t) ∧
      (¬ (shade I v oa z).sameIn (shade J w oc z) s t →
          (shade I v oa z).rule (shade J w oc z) k s t))
    (S : ∀ s ∈ I, ∀ t ∈ J, v s = w t →
      (∀ e, ¬ (shade I v oa z).crossesAt (shade J w oc z) s t e) ∧
      (∀ e d, (shade I v oa z).signed (shade J w oc z) k s t e d → d = oc - oa))
    (hs : s ∈ I) (ht : t ∈ J) (h0 : v s = w t) :
    ¬ (shade I v oa z).sameIn (shade J w oc z) s t := by
  intro hin
  classical
  set P : ℝ → Prop := fun x => ∃ y ∈ J, y ≤ t ∧ w y = v x with hP
  set σ : ℝ → ℝ := fun x => if h : P x then h.choose else t with hσ
  have hσP : ∀ x, P x → σ x ≤ t ∧ w (σ x) = v x := by
    intro x hx
    simp only [hσ, dif_pos hx]
    exact hx.choose_spec.2
  -- every earlier point of the first line lies on the earlier part of the second
  have all : ∀ x ≤ s, P x := by
    by_contra hc
    push Not at hc
    obtain ⟨x0, hx0, hn⟩ := hc
    set S' : Set ℝ := {x | x ≤ s ∧ ∀ x' ∈ Icc x s, P x'} with hS'
    obtain ⟨δ, hδ, hfol⟩ := in_follow hv hw La Lc hs ht h0 hin
    have hne : s - δ ∈ S' := ⟨by linarith, hfol⟩
    have hbdd : BddBelow S' := ⟨x0, fun x hx => by
      by_contra h
      exact hn (hx.2 x0 ⟨(not_le.1 h).le, hx0⟩)⟩
    set m := sInf S' with hm
    have hms : m < s := lt_of_le_of_lt (csInf_le hbdd hne) (by linarith)
    have hmI : m ∈ I := hv.low s hs hms.le
    have above : ∀ x ∈ Ioc m s, P x := by
      intro x hx
      obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt ⟨_, hne⟩ hx.1
      exact hy.2 x ⟨hyx.le, hx.2⟩
    have Pm : P m := by
      have hlim : Tendsto (fun x => w (σ x)) (𝓝[Ioc m s] m) (𝓝 (v m)) := by
        have : Tendsto v (𝓝[Ioc m s] m) (𝓝 (v m)) :=
          (hv.cont.continuousAt (hv.op.mem_nhds hmI)).tendsto.mono_left inf_le_left
        exact this.congr' (eventually_mem_nhdsWithin.mono fun x hx => (hσP x (above x hx)).2.symm)
      have : (𝓝[Ioc m s] m).NeBot := left_nhdsWithin_Ioc_neBot hms
      obtain ⟨y0, hy0, e0, _⟩ := back_closed hw ht (y := σ)
        (eventually_mem_nhdsWithin.mono fun x hx => (hσP x (above x hx)).1) hlim
      exact ⟨y0, hw.low t ht hy0, hy0, e0⟩
    have closed : ∀ x ∈ Icc m s, P x := by
      intro x hx
      rcases eq_or_lt_of_le hx.1 with h | h
      · exact h ▸ Pm
      · exact above x ⟨h, hx.2⟩
    have mS : m ∈ S' := ⟨hms.le, closed⟩
    obtain ⟨hcont, hmono, hσs⟩ :=
      follow_of_all hv hw hs ht h0 hms fun x hx => hσP x (closed x hx)
    have hmJ : σ m ∈ J := hw.low t ht (hσP m Pm).1
    have hcontact : v m = w (σ m) := (hσP m Pm).2.symm
    have hlt : σ m < t :=
      hσs ▸ hmono (left_mem_Icc.2 hms.le) (right_mem_Icc.2 hms.le) hms
    have hout : (shade I v oa z).sameOut (shade J w oc z) m (σ m) := by
      refine ⟨s, hs, t, ht, hms, hlt, ?_⟩
      have h1 := arc_of_fol (α := (shade I v oa z).pos) (β := (shade J w oc z).pos) (σ := σ) hms
        (shade_cont hv hs m) (hσs.symm ▸ shade_cont hw ht (σ m))
        ⟨hcont, hmono, fun r hr => by
          rw [shade_pos, shade_pos, (hσP r (closed r hr)).2]⟩
      rw [hσs] at h1
      rw [piece_arc, piece_arc]; exact h1
    have hin' : (shade I v oa z).sameIn (shade J w oc z) m (σ m) := by
      by_contra hc
      exact not_sameOut_of_rule hD ((M m hmI _ hmJ hcontact).2 hc) (S m hmI _ hmJ hcontact).1
        (S m hmI _ hmJ hcontact).2 hout
    obtain ⟨δ', hδ', hfol'⟩ := in_follow hv hw La Lc hmI hmJ hcontact hin'
    have : m - δ' ∈ S' := by
      refine ⟨by linarith, fun x hx => ?_⟩
      rcases le_total x m with h | h
      · obtain ⟨y, hy, hyle, e⟩ := hfol' x ⟨hx.1, h⟩
        exact ⟨y, hy, hyle.trans hlt.le, e⟩
      · exact closed x ⟨h, hx.2⟩
    have := csInf_le hbdd this
    linarith
  -- the two heights agree
  have whole : ∀ m < s, ContinuousOn σ (Icc m s) ∧ StrictMonoOn σ (Icc m s) ∧ σ s = t :=
    fun m hm => follow_of_all hv hw hs ht h0 hm fun x hx => hσP x (all x hx.2)
  have hσs : σ s = t := (whole (s - 1) (by linarith)).2.2
  have hmono : StrictMonoOn σ (Iic s) := by
    intro x hx y hy hxy
    have hm : min x (s - 1) < s := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    exact (whole _ hm).2.1 ⟨min_le_left _ _, hx⟩ ⟨(min_le_left _ _).trans hxy.le, hy⟩ hxy
  have hcont : ContinuousOn σ (Iic s) := by
    intro x hx
    have hm : min x s - 1 < s := by
      have := min_le_right x s; linarith
    have hmx : min x s - 1 < x := by
      have := min_le_left x s; linarith
    refine ((whole _ hm).1 x ⟨hmx.le, hx⟩).mono_of_mem_nhdsWithin ?_
    exact mem_of_superset (inter_mem_nhdsWithin (Iic s) (Ioi_mem_nhds hmx))
      fun r hr => ⟨(mem_Ioi.1 hr.2).le, hr.1⟩
  have hσle : ∀ x ≤ s, σ x ≤ t := fun x hx => (hσP x (all x hx)).1
  have hσJ : ∀ x ≤ s, σ x ∈ J := fun x hx => hw.low t ht (hσle x hx)
  have hI : Iic s ⊆ I := hv.low s hs
  -- the matching clock goes back to the beginning
  have hbot : Tendsto σ atBot atBot := by
    refine tendsto_atBot.2 fun q => ?_
    by_cases h : ∃ x ≤ s, σ x ≤ q
    · obtain ⟨x, hx, hq⟩ := h
      filter_upwards [eventually_le_atBot x] with r hr
      exact (hmono.monotoneOn (hr.trans hx) hx hr).trans hq
    · push Not at h
      exfalso
      have hsub : Icc q t ⊆ J := fun r hr => hw.low t ht hr.2
      obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn
        (Complex.continuous_re.comp_continuousOn (hw.cont.mono hsub))).bddBelow
      have h1 := (hv.far.eventually (eventually_lt_atBot B)).and (eventually_le_atBot s)
      obtain ⟨r, hr, hrs⟩ := h1.exists
      have : B ≤ (w (σ r)).re := hB ⟨σ r, ⟨(h r hrs).le, hσle r hrs⟩, rfl⟩
      rw [(hσP r (all r hrs)).2] at this
      exact absurd hr (not_lt.2 this)
  -- the secant arguments agree
  set D : Set (ℝ × ℝ) := {p | p.1 < p.2 ∧ p.2 ≤ s} with hDdef
  have hDc : Convex ℝ D := by
    intro p hp q hq a b ha hb hab
    refine ⟨?_, ?_⟩
    · change a * p.1 + b * q.1 < a * p.2 + b * q.2
      rcases eq_or_lt_of_le ha with h | h
      · have hb' : b = 1 := by linarith
        subst hb'; rw [← h]; linarith [hq.1]
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp.1 h)
          (mul_le_mul_of_nonneg_left hq.1.le hb)
    · change a * p.2 + b * q.2 ≤ s
      calc a * p.2 + b * q.2 ≤ a * s + b * s :=
            add_le_add (mul_le_mul_of_nonneg_left hp.2 ha) (mul_le_mul_of_nonneg_left hq.2 hb)
        _ = s := by rw [← add_mul, hab, one_mul]
  have hD1 : ∀ p ∈ D, p.1 ≤ s := fun p hp => (hp.1.le.trans hp.2)
  have hDI : D ⊆ secantDomain I := fun p hp => ⟨hI (hD1 p hp), hI hp.2, hp.1⟩
  set τ : ℝ × ℝ → ℝ × ℝ := fun p => (σ p.1, σ p.2) with hτ
  have hτD : MapsTo τ D (secantDomain J) := fun p hp =>
    ⟨hσJ _ (hD1 p hp), hσJ _ hp.2, hmono (hD1 p hp) hp.2 hp.1⟩
  have hτc : ContinuousOn τ D :=
    (hcont.comp continuousOn_fst fun p hp => hD1 p hp).prodMk
      (hcont.comp continuousOn_snd fun p hp => hp.2)
  obtain ⟨⟨c1, A1⟩, N1⟩ := hv.spec
  obtain ⟨⟨c2, A2⟩, N2⟩ := hw.spec
  set g : ℝ × ℝ → ℝ := fun p => logSecants I v p.1 p.2 - logSecants J w (σ p.1) (σ p.2) with hg
  have hgc : ContinuousOn g D := (c1.mono hDI).sub (c2.comp hτc hτD)
  have hint : ∀ p ∈ D, ∃ n : ℤ, g p = n * (2 * π) := by
    intro p hp
    have h1 := A1 p (hDI hp)
    have h2 := A2 (τ p) (hτD hp)
    simp only [hτ, (hσP p.1 (all _ (hD1 p hp))).2, (hσP p.2 (all _ hp.2)).2] at h2
    exact argOf_diff h1 h2
  obtain ⟨x, hx1, hx2, hxs⟩ :
      ∃ x, logSecants I v x s = (v s - v x).arg ∧ logSecants J w (σ x) t = (w t - w (σ x)).arg ∧
        x < s :=
    ((N1 s hs).and ((hbot.eventually (N2 t ht)).and (eventually_lt_atBot s))).exists
  have hg0 : g (x, s) = 0 := by
    simp only [hg, hσs, hx1, hx2, (hσP x (all x hxs.le)).2, h0, sub_self]
  have hzero := turns_zero hDc.isPreconnected hgc hint (p0 := (x, s)) ⟨hxs, le_rfl⟩ hg0
  have harg : ∀ x y, x < y → y ≤ s →
      (shade I v oa z).arg x y = (shade J w oc z).arg (σ x) (σ y) := by
    intro x y hxy hy
    have h1 := hzero (x, y) ⟨hxy, hy⟩
    simp only [hg, sub_eq_zero] at h1
    change logSecants I v x y + expTurn (v x) (v y) =
      logSecants J w (σ x) (σ y) + expTurn (w (σ x)) (w (σ y))
    rw [h1, (hσP x (all x (hxy.le.trans hy))).2, (hσP y (all y hy)).2]
  obtain ⟨u, _, q, _, hus, hqt, _, hh⟩ := (M s hs t ht h0).1 hin
  -- a matched pair just before the contact
  have hsat : Tendsto σ (𝓝[<] s) (𝓝 t) := by
    have := (hcont s self_mem_Iic).mono Iio_subset_Iic_self
    rwa [ContinuousWithinAt, hσs] at this
  obtain ⟨x1, hx1u, hx1s, hx1q⟩ : ∃ x1, u < x1 ∧ x1 < s ∧ q < σ x1 := by
    have h1 : ∀ᶠ r in 𝓝[<] s, u < r ∧ r < s ∧ q < σ r :=
      ((eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hus)).and
        (eventually_mem_nhdsWithin.and (hsat.eventually (lt_mem_nhds hqt))))
    exact h1.exists
  have hx1t : σ x1 < t := hσs ▸ hmono (show x1 ∈ Iic s from hx1s.le) self_mem_Iic hx1s
  have hcx : ContinuousAt σ x1 := hcont.continuousAt (Iic_mem_nhds hx1s)
  have key := hh x1 ⟨hx1u.le, hx1s.le⟩ (σ x1) ⟨hx1q.le, hx1t.le⟩
    (by rw [shade_pos, shade_pos, (hσP x1 (all x1 hx1s.le)).2])
  have hlim : Tendsto (fun r => (((x1, σ x1), (r, σ r)) : (ℝ × ℝ) × (ℝ × ℝ))) (𝓝[>] x1)
      (𝓝 ((x1, σ x1), (x1, σ x1))) :=
    tendsto_const_nhds.prodMk_nhds
      ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds (hcx.mono_left nhdsWithin_le_nhds))
  have hev : ∀ᶠ r in 𝓝[>] x1, x1 < r ∧ r < s :=
    eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hx1s))
  obtain ⟨r, hr, hxr, hrs⟩ := ((hlim.eventually key).and hev).exists
  have hσr : σ x1 < σ r := hmono (show x1 ∈ Iic s from hx1s.le) (show r ∈ Iic s from hrs.le) hxr
  have hσrt : σ r < t := hσs ▸ hmono (show r ∈ Iic s from hrs.le) self_mem_Iic hrs
  have e := hr ⟨hx1u.le, hx1s.le⟩ ⟨hx1q.le, hx1t.le⟩ ⟨(hx1u.trans hxr).le, hrs.le⟩
    ⟨(hx1q.trans hσr).le, hσrt.le⟩ hxr hσr
    (by rw [shade_pos, shade_pos, (hσP x1 (all x1 hx1s.le)).2])
    (by rw [shade_pos, shade_pos, (hσP r (all r hrs.le)).2])
  dsimp only at e
  rw [harg x1 r hxr hrs.le] at e
  exact hD (by
    change oa + chi k * _ = oc + chi k * _ at e
    linarith)

end IGBlueprint.Lib.P11Bounce
