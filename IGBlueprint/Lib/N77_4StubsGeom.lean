import IGBlueprint.Lib.N29_5Projection
import IGBlueprint.Lib.N34_4SideLocal

/-!
The geometry of a proper line lying between a proper line and its deck translate: the order of the
common points, the sides at such a point, the comparison of two such strips and the propagation of
a component along the middle line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair Above)

namespace IGBlueprint.Lib.N77_4StubsGeom

open IGBlueprint IGBlueprint.Lib

/-! ### Deck translates of a line -/

/-- The vertical step of the `k`-th deck translation. -/
def step (k : ℤ) : ℂ := ((2 * Real.pi * k : ℝ) : ℂ) * I

/-- The `k`-th deck translate of a line. -/
def sh (k : ℤ) (f : ℝ → ℂ) : ℝ → ℂ := fun t => f t + step k

theorem step_zero : step 0 = 0 := by simp [step]

theorem step_add (j k : ℤ) : step (j + k) = step j + step k := by
  simp only [step]; push_cast; ring

theorem step_re (k : ℤ) : (step k).re = 0 := by simp [step]

theorem step_im (k : ℤ) : (step k).im = 2 * Real.pi * k := by simp [step]

theorem sh_zero (f : ℝ → ℂ) : sh 0 f = f := by
  funext t; simp [sh, step_zero]

theorem proper_sh {f : ℝ → ℂ} (hf : ProperLine f) (k : ℤ) : ProperLine (sh k f) := by
  have hre : Complex.re ∘ sh k f = Complex.re ∘ f := by
    funext t; simp [sh, step_re]
  refine ⟨hf.cont.add continuous_const, fun s t hst => hf.inj (add_right_cancel hst), ?_, ?_⟩
  · rw [hre]; exact hf.lo
  · rw [hre]; exact hf.hi

theorem mem_range_sh {f : ℝ → ℂ} {k : ℤ} {z : ℂ} : z ∈ range (sh k f) ↔ z - step k ∈ range f := by
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, by simp [sh]⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, by simp [sh, ht]⟩

theorem above_self {f : ℝ → ℂ} (hf : ProperLine f) : Above f f := fun _ hz =>
  (hf.subset_closure_sides hz).1

theorem above_shift {f : ℝ → ℂ} (hf : ProperLine f) (h : Above f (sh 1 f)) {i j : ℤ}
    (hij : i ≤ j) : Above (sh i f) (sh j f) := by
  have hstep : ∀ n : ℤ, Above (sh n f) (sh (n + 1) f) := by
    intro n
    have h' := N29_1.above_translate (2 * Real.pi * n) h
    have e : (fun t => sh 1 f t + ((2 * Real.pi * n : ℝ) : ℂ) * I) = sh (n + 1) f := by
      funext t
      simp only [sh, step]; push_cast; ring
    rw [e] at h'
    exact h'
  induction j, hij using Int.le_induction with
  | base => exact above_self (proper_sh hf i)
  | succ n _ ih =>
    exact N29_1.Above.trans (proper_sh hf i) (proper_sh hf n) ih (hstep n)

variable {a b : ℝ → ℂ}

theorem up_mono (ha : ProperLine a) (h : Above a (sh 1 a)) {i j : ℤ} (hij : i ≤ j) :
    upSet (sh j a) ⊆ upSet (sh i a) :=
  N29_1.Above.up_subset (proper_sh ha i) (proper_sh ha j) (above_shift ha h hij)

theorem down_mono (ha : ProperLine a) (h : Above a (sh 1 a)) {i j : ℤ} (hij : i ≤ j) :
    downSet (sh i a) ⊆ downSet (sh j a) :=
  N29_1.Above.down_subset (proper_sh ha i) (proper_sh ha j) (above_shift ha h hij)

theorem range_up (ha : ProperLine a) (h : Above a (sh 1 a)) {i k : ℤ} (hik : i ≤ k) :
    range (sh k a) ⊆ closure (upSet (sh i a)) :=
  above_shift ha h hik

theorem range_down (ha : ProperLine a) (h : Above a (sh 1 a)) {k j : ℤ} (hkj : k ≤ j) :
    range (sh k a) ⊆ closure (downSet (sh j a)) :=
  N29_1.Above.dual (proper_sh ha k) (proper_sh ha j) (above_shift ha h hkj)

/-- A point on two translates lies on every translate between them. -/
theorem range_between (ha : ProperLine a) (h : Above a (sh 1 a)) {i j k : ℤ} (hji : j ≤ i)
    (hik : i ≤ k) {p : ℂ} (hj : p ∈ range (sh j a)) (hk : p ∈ range (sh k a)) :
    p ∈ range (sh i a) := by
  rw [← (proper_sh ha i).closure_up_inter]
  exact ⟨range_up ha h hik hk, range_down ha h hji hj⟩

/-! ### The open gap -/

/-- The open strip between a line and its first translate. -/
def gap (a : ℝ → ℂ) : Set ℂ := upSet a ∩ downSet (sh 1 a)

theorem isOpen_gap (ha : ProperLine a) : IsOpen (gap a) :=
  ha.sides.1.inter (proper_sh ha 1).sides.2.1

theorem gap_notMem (ha : ProperLine a) (h : Above a (sh 1 a)) {p : ℂ} (hp : p ∈ gap a) (k : ℤ) :
    p ∉ range (sh k a) := by
  intro hk
  rcases le_or_gt k 0 with hk0 | hk0
  · have := range_down ha h hk0 hk
    rw [sh_zero] at this
    exact Set.disjoint_left.1 ha.disjoint_closure_down hp.1 this
  · have := range_up ha h (show (1 : ℤ) ≤ k by omega) hk
    exact Set.disjoint_left.1 (proper_sh ha 1).disjoint_closure_up hp.2 this

theorem gap_notMem_range (ha : ProperLine a) (h : Above a (sh 1 a)) {p : ℂ} (hp : p ∈ gap a) :
    p ∉ range a ∧ p ∉ range (sh 1 a) :=
  ⟨by simpa [sh_zero] using gap_notMem ha h hp 0, gap_notMem ha h hp 1⟩

theorem upSet_sh (k : ℤ) (f : ℝ → ℂ) {p : ℂ} : p ∈ upSet (sh k f) ↔ p - step k ∈ upSet f := by
  have e : sh k f = fun t => f t + ((2 * Real.pi * k : ℝ) : ℂ) * I := rfl
  rw [e, N29_1.upSet_translate]
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa [N29_1.vshift_apply, step] using hq
  · intro hp
    exact ⟨p - step k, hp, by simp [N29_1.vshift_apply, step]⟩

/-- A point within reach of a translate of a gap point, and in the closed gap, is near that point
itself. -/
theorem gap_offset (ha : ProperLine a) (h : Above a (sh 1 a)) {w : ℂ} {ε : ℝ}
    (hball : ball w ε ⊆ gap a) {p : ℂ} (hp : p ∈ closure (gap a)) {k : ℤ}
    (hk : ‖p - (w + step k)‖ < ε) : k = 0 := by
  have hpb : p ∈ ball (w + step k) ε := by rwa [mem_ball, dist_eq_norm]
  obtain ⟨q, hqb, hq⟩ := mem_closure_iff.1 hp _ isOpen_ball hpb
  have hqk : q - step k ∈ gap a := by
    refine hball ?_
    rw [mem_ball, dist_eq_norm] at hqb ⊢
    rwa [show q - step k - w = q - (w + step k) by ring]
  by_contra hk0
  have hup : q ∈ upSet (sh k a) := (upSet_sh k a).2 hqk.1
  rcases lt_or_gt_of_ne hk0 with hneg | hpos
  · have hneg' : step (-k) = -step k := by simp only [step]; push_cast; ring
    have h1 : q - step k ∈ upSet (sh (-k) a) := by
      rw [upSet_sh, hneg', sub_neg_eq_add, sub_add_cancel]
      exact hq.1
    exact Set.disjoint_left.1 (proper_sh ha 1).sides.2.2.1
      (up_mono ha h (show (1 : ℤ) ≤ -k by omega) h1) hqk.2
  · have : q ∈ upSet (sh 1 a) := up_mono ha h (show (1 : ℤ) ≤ k by omega) hup
    exact Set.disjoint_left.1 (proper_sh ha 1).sides.2.2.1 this hq.2

/-! ### A strand: a line in the closed gap -/

structure Strand (a b : ℝ → ℂ) : Prop where
  pa : ProperLine a
  pb : ProperLine b
  lo : Above a b
  hi : Above b (sh 1 a)
  off : ∀ t₁ t₂ : ℝ, t₁ < t₂ → ∃ t ∈ Ioo t₁ t₂, b t ∉ range a ∧ b t ∉ range (sh 1 a)

theorem Strand.ord (s : Strand a b) : Above a (sh 1 a) :=
  N29_1.Above.trans s.pa s.pb s.lo s.hi

theorem Strand.up (s : Strand a b) (t : ℝ) : b t ∈ closure (upSet a) :=
  s.lo (mem_range_self t)

theorem Strand.down (s : Strand a b) (t : ℝ) : b t ∈ closure (downSet (sh 1 a)) :=
  N29_1.Above.dual s.pb (proper_sh s.pa 1) s.hi (mem_range_self t)

theorem Strand.mem_gap (s : Strand a b) {t : ℝ} (ht : b t ∉ range a)
    (ht' : b t ∉ range (sh 1 a)) : b t ∈ gap a := by
  refine ⟨?_, ?_⟩
  · have hc : b t ∈ upSet a ∪ downSet a := by
      rw [s.pa.sides.2.2.2.1]; exact ht
    exact hc.resolve_right fun hd => Set.disjoint_left.1 s.pa.disjoint_closure_up hd (s.up t)
  · have hc : b t ∈ upSet (sh 1 a) ∪ downSet (sh 1 a) := by
      rw [(proper_sh s.pa 1).sides.2.2.2.1]; exact ht'
    exact hc.resolve_left fun hu =>
      Set.disjoint_left.1 (proper_sh s.pa 1).disjoint_closure_down hu (s.down t)

/-- Any closed set holding the off-wall times before `T` holds all times before `T`. -/
theorem Strand.dense_before (s : Strand a b) {C : Set ℂ} (hC : IsClosed C) {T : ℝ}
    (h : ∀ u < T, b u ∈ gap a → b u ∈ C) : ∀ u ≤ T, b u ∈ C := by
  intro u hu
  have hu' : u ∈ closure {v | v < T ∧ b v ∈ gap a} := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨v, hv, h1, h2⟩ := s.off (u - ε) u (by linarith)
    refine ⟨v, ⟨lt_of_lt_of_le hv.2 hu, s.mem_gap h1 h2⟩, ?_⟩
    rw [Real.dist_eq, abs_of_pos (by linarith [hv.2])]
    linarith [hv.1]
  have hsub : closure {v | v < T ∧ b v ∈ gap a} ⊆ b ⁻¹' C :=
    closure_minimal (fun v hv => h v hv.1 hv.2) (hC.preimage s.pb.cont)
  exact hsub hu'

theorem Strand.mem_closure_gap (s : Strand a b) (t : ℝ) : b t ∈ closure (gap a) :=
  s.dense_before isClosed_closure (T := t) (fun _ _ h => subset_closure h) t le_rfl

/-- A common point of the two walls lies on the strand. -/
theorem Strand.pinch_mem (s : Strand a b) {p : ℂ} (h0 : p ∈ range a) (h1 : p ∈ range (sh 1 a)) :
    p ∈ range b := by
  rw [← s.pb.closure_up_inter]
  exact ⟨s.hi h1, N29_1.Above.dual s.pa s.pb s.lo h0⟩

/-! ### The cut at a common point of the walls -/

/-- The properties of the crosscut through a common point `z` of the walls. -/
structure Cut (a : ℝ → ℂ) (z : ℂ) (V W : Set ℂ) : Prop where
  oV : IsOpen V
  oW : IsOpen W
  disj : Disjoint V W
  cover : gap a ⊆ V ∪ W
  far : ∃ R : ℝ, ∀ w : ℂ, R < w.re → w ∈ W
  cross : ∀ f : ℝ → ℂ, ProperLine f → Disjoint (range f) (downSet a) →
    Disjoint (range f) (upSet (sh 1 a)) → ∀ s, f s = z → (∀ u < s, f u ∈ V) ∧ (∀ u, s < u → f u ∈ W)

variable {z : ℂ} {V W : Set ℂ}

/-- The lines of a strip meet the cut only at `z`, and cross it there. -/
def Inside (a f : ℝ → ℂ) : Prop :=
  ProperLine f ∧ Disjoint (range f) (downSet a) ∧ Disjoint (range f) (upSet (sh 1 a))

theorem inside_lower (ha : ProperLine a) (h : Above a (sh 1 a)) : Inside a a := by
  refine ⟨ha, ?_, ?_⟩
  · exact Set.disjoint_left.2 fun p hp hd => by
      have : p ∈ upSet a ∪ downSet a := Or.inr hd
      rw [ha.sides.2.2.2.1] at this
      exact this hp
  · refine Set.disjoint_left.2 fun p hp hu => ?_
    have := N29_1.Above.dual ha (proper_sh ha 1) h hp
    exact Set.disjoint_left.1 (proper_sh ha 1).disjoint_closure_down hu this

theorem inside_upper (ha : ProperLine a) (h : Above a (sh 1 a)) : Inside a (sh 1 a) := by
  refine ⟨proper_sh ha 1, ?_, ?_⟩
  · exact Set.disjoint_left.2 fun p hp hd =>
      Set.disjoint_left.1 ha.disjoint_closure_up hd (h hp)
  · exact Set.disjoint_left.2 fun p hp hu => by
      have : p ∈ upSet (sh 1 a) ∪ downSet (sh 1 a) := Or.inl hu
      rw [(proper_sh ha 1).sides.2.2.2.1] at this
      exact this hp

theorem Strand.inside (s : Strand a b) : Inside a b := by
  refine ⟨s.pb, ?_, ?_⟩
  · refine Set.disjoint_left.2 fun p hp hd => ?_
    obtain ⟨t, rfl⟩ := hp
    exact Set.disjoint_left.1 s.pa.disjoint_closure_up hd (s.up t)
  · refine Set.disjoint_left.2 fun p hp hu => ?_
    obtain ⟨t, rfl⟩ := hp
    exact Set.disjoint_left.1 (proper_sh s.pa 1).disjoint_closure_down hu (s.down t)

/-- **The lines of a strip pass its common points in the same order.** -/
theorem Cut.after (c : Cut a z V W) {f g : ℝ → ℂ} (hf : Inside a f) (hg : Inside a g)
    {s₀ r₀ s t : ℝ} (hf0 : f s₀ = z) (hg0 : g r₀ = z) (e : f s = g t) (h : s₀ < s) : r₀ < t := by
  have hW : f s ∈ W := (c.cross f hf.1 hf.2.1 hf.2.2 s₀ hf0).2 s h
  obtain ⟨hgV, -⟩ := c.cross g hg.1 hg.2.1 hg.2.2 r₀ hg0
  rcases lt_trichotomy t r₀ with htr | htr | htr
  · rw [e] at hW
    exact absurd hW (Set.disjoint_left.1 c.disj (hgV t htr))
  · rw [htr, hg0, ← hf0] at e
    exact absurd (hf.1.inj e) h.ne'
  · exact htr

/-- A connected set which misses the walls before `z` and meets the gap before `z` stays there. -/
theorem Cut.trap (c : Cut a z V W) (ha : ProperLine a) (h : Above a (sh 1 a)) {s₀ s₁ : ℝ}
    (h0 : a s₀ = z) (h1 : sh 1 a s₁ = z) {K : Set ℂ} (hK : IsPreconnected K)
    (hK0 : Disjoint K (a '' Iic s₀)) (hK1 : Disjoint K (sh 1 a '' Iic s₁))
    (hne : (K ∩ (V ∩ gap a)).Nonempty) : K ⊆ V ∩ gap a := by
  have hopen : IsOpen (V ∩ gap a) := c.oV.inter (isOpen_gap ha)
  refine hK.subset_left_of_subset_union (v := (closure (V ∩ gap a))ᶜ) hopen
    isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) ?_ hne
  intro w hw
  by_cases hcl : w ∈ closure (V ∩ gap a)
  swap
  · exact Or.inr hcl
  left
  have hwV : w ∈ closure V := closure_mono inter_subset_left hcl
  have hwW : w ∉ W := fun hW =>
    Set.disjoint_left.1 (c.disj.closure_left c.oW) hwV hW
  have hwa : w ∉ range a := by
    rintro ⟨u, rfl⟩
    rcases le_or_gt u s₀ with hu | hu
    · exact Set.disjoint_left.1 hK0 hw ⟨u, hu, rfl⟩
    · have hi := inside_lower ha h
      exact hwW ((c.cross a hi.1 hi.2.1 hi.2.2 s₀ h0).2 u hu)
  have hwa1 : w ∉ range (sh 1 a) := by
    rintro ⟨u, rfl⟩
    rcases le_or_gt u s₁ with hu | hu
    · exact Set.disjoint_left.1 hK1 hw ⟨u, hu, rfl⟩
    · have hi := inside_upper ha h
      exact hwW ((c.cross _ hi.1 hi.2.1 hi.2.2 s₁ h1).2 u hu)
  have hwg : w ∈ closure (gap a) := closure_mono inter_subset_right hcl
  have hg : w ∈ gap a := by
    refine ⟨?_, ?_⟩
    · have hc : w ∈ upSet a ∪ downSet a := by rw [ha.sides.2.2.2.1]; exact hwa
      exact hc.resolve_right fun hd => Set.disjoint_left.1 ha.disjoint_closure_up hd
        (closure_mono inter_subset_left hwg)
    · have hc : w ∈ upSet (sh 1 a) ∪ downSet (sh 1 a) := by
        rw [(proper_sh ha 1).sides.2.2.2.1]; exact hwa1
      exact hc.resolve_left fun hu => Set.disjoint_left.1 (proper_sh ha 1).disjoint_closure_down
        hu (closure_mono inter_subset_right hwg)
  exact ⟨(c.cover hg).resolve_right hwW, hg⟩

/-! ### Two strips with the same walls before a common point -/

/-- A point before the cut in one gap is in the other gap, when the walls agree before `z`. -/
theorem gap_transfer {a a' : ℝ → ℂ} {z : ℂ} {V W V' W' : Set ℂ} (ha : ProperLine a)
    (h : Above a (sh 1 a)) (c : Cut a z V W) (ha' : ProperLine a') (h' : Above a' (sh 1 a'))
    (c' : Cut a' z V' W') {t₀ t₁ s₀ s₁ : ℝ} (hz0 : a t₀ = z) (hz1 : sh 1 a t₁ = z)
    (hz0' : a' s₀ = z) (hz1' : sh 1 a' s₁ = z) (hl0 : a '' Iic t₀ = a' '' Iic s₀)
    (hl1 : sh 1 a '' Iic t₁ = sh 1 a' '' Iic s₁) {w : ℂ} (hwg : w ∈ gap a') (hwV : w ∈ V') :
    connectedComponentIn (gap a') w ⊆ gap a := by
  have p1 : ProperLine (sh 1 a) := proper_sh ha 1
  have p1' : ProperLine (sh 1 a') := proper_sh ha' 1
  set Q := connectedComponentIn (gap a') w with hQ
  have hQo : IsOpen Q := (isOpen_gap ha').connectedComponentIn
  have hQc : IsPreconnected Q := isPreconnected_connectedComponentIn
  have hwQ : w ∈ Q := mem_connectedComponentIn hwg
  have hQg : Q ⊆ gap a' := connectedComponentIn_subset _ _
  have hQV : Q ⊆ V' := hQc.subset_left_of_subset_union c'.oV c'.oW c'.disj
    (hQg.trans c'.cover) ⟨w, hwQ, hwV⟩
  obtain ⟨R, hR⟩ := c'.far
  have hQR : closure Q ⊆ {p | p.re ≤ R} := by
    refine closure_minimal (fun p hp => ?_) (isClosed_le continuous_re continuous_const)
    by_contra hc
    exact Set.disjoint_left.1 c'.disj (hQV hp) (hR p (not_le.1 hc))
  have hrel : ∀ p ∈ closure Q, p ∈ gap a' → p ∈ Q := by
    intro p hp hpg
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_gap ha') p hpg
    obtain ⟨q, hq, hqp⟩ := Metric.mem_closure_iff.1 hp r hr
    have hu : IsPreconnected (Q ∪ ball p r) :=
      hQc.union q hq (by rwa [mem_ball, dist_comm]) (convex_ball p r).isPreconnected
    exact hu.subset_connectedComponentIn (Or.inl hwQ) (union_subset hQg hball)
      (Or.inr (mem_ball_self hr))
  have hfr : ∀ p ∈ closure Q, p ∉ Q → p ∈ a '' Iic t₀ ∨ p ∈ sh 1 a '' Iic t₁ := by
    intro p hp hpQ
    have hpg : p ∈ closure (gap a') := closure_mono hQg hp
    have hpW : p ∉ W' := fun hW => Set.disjoint_left.1 (c'.disj.closure_left c'.oW)
      (closure_mono hQV hp) hW
    by_cases h0 : p ∈ range a'
    · obtain ⟨u, rfl⟩ := h0
      left
      rw [hl0]
      refine ⟨u, ?_, rfl⟩
      by_contra hc
      have hi := inside_lower ha' h'
      exact hpW ((c'.cross a' hi.1 hi.2.1 hi.2.2 s₀ hz0').2 u (not_le.1 hc))
    · by_cases h1 : p ∈ range (sh 1 a')
      · obtain ⟨u, rfl⟩ := h1
        right
        rw [hl1]
        refine ⟨u, ?_, rfl⟩
        by_contra hc
        have hi := inside_upper ha' h'
        exact hpW ((c'.cross _ hi.1 hi.2.1 hi.2.2 s₁ hz1').2 u (not_le.1 hc))
      · exfalso
        refine hpQ (hrel p hp ⟨?_, ?_⟩)
        · have hc : p ∈ upSet a' ∪ downSet a' := by rw [ha'.sides.2.2.2.1]; exact h0
          exact hc.resolve_right fun hd => Set.disjoint_left.1 ha'.disjoint_closure_up hd
            (closure_mono inter_subset_left hpg)
        · have hc : p ∈ upSet (sh 1 a') ∪ downSet (sh 1 a') := by
            rw [p1'.sides.2.2.2.1]; exact h1
          exact hc.resolve_left fun hu => Set.disjoint_left.1 p1'.disjoint_closure_down
            hu (closure_mono inter_subset_right hpg)
  have hsub0 : a '' Iic t₀ ⊆ range a' := by rw [hl0]; exact image_subset_range _ _
  have hsub1 : sh 1 a '' Iic t₁ ⊆ range (sh 1 a') := by rw [hl1]; exact image_subset_range _ _
  -- the frontier is on neither wall alone
  have hne0 : ∃ p ∈ closure Q, p ∉ Q ∧ p ∉ range a' := by
    by_contra hc
    push Not at hc
    have hsub : upSet a' ⊆ Q ∪ (closure Q)ᶜ := by
      intro p hp
      by_cases hcl : p ∈ closure Q
      · refine Or.inl (by_contra fun hpQ => ?_)
        have : p ∈ upSet a' ∪ downSet a' := Or.inl hp
        rw [ha'.sides.2.2.2.1] at this
        exact this (hc p hcl hpQ)
      · exact Or.inr hcl
    have hall : upSet a' ⊆ Q := ha'.sides.2.2.2.2.1.subset_left_of_subset_union hQo
      isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) hsub
      ⟨w, hwg.1, hwQ⟩
    obtain ⟨Y, hY⟩ := p1'.sides.2.2.2.2.2.2.1
    have hp := hY Y le_rfl
    have hp0 : (Y : ℂ) * I ∈ upSet a' := by
      have := up_mono ha' h' (show (0 : ℤ) ≤ 1 by omega) hp
      rwa [sh_zero] at this
    exact Set.disjoint_left.1 p1'.sides.2.2.1 hp (hQg (hall hp0)).2
  have hne1 : ∃ p ∈ closure Q, p ∉ Q ∧ p ∉ range (sh 1 a') := by
    by_contra hc
    push Not at hc
    have hsub : downSet (sh 1 a') ⊆ Q ∪ (closure Q)ᶜ := by
      intro p hp
      by_cases hcl : p ∈ closure Q
      · refine Or.inl (by_contra fun hpQ => ?_)
        have : p ∈ upSet (sh 1 a') ∪ downSet (sh 1 a') := Or.inr hp
        rw [p1'.sides.2.2.2.1] at this
        exact this (hc p hcl hpQ)
      · exact Or.inr hcl
    have hall : downSet (sh 1 a') ⊆ Q := p1'.sides.2.2.2.2.2.1.subset_left_of_subset_union hQo
      isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) hsub
      ⟨w, hwg.2, hwQ⟩
    obtain ⟨Y, hY⟩ := ha'.sides.2.2.2.2.2.2.2
    have hp := hY Y le_rfl
    have hp1 : (Y : ℂ) * I ∈ downSet (sh 1 a') := by
      have := down_mono ha' h' (show (0 : ℤ) ≤ 1 by omega) (by rwa [sh_zero])
      exact this
    exact Set.disjoint_left.1 ha'.sides.2.2.1 (hQg (hall hp1)).1 hp
  -- the tails of the walls of the other strip avoid the component
  have tail : ∀ (f : ℝ → ℂ), ProperLine f → ∀ r : ℝ, (∀ u, r < u → f u ∈ closure Q → f u ∈ Q) →
      Disjoint (f '' Ioi r) (closure Q) := by
    intro f hf r hfQ
    have hsub : f '' Ioi r ⊆ Q ∪ (closure Q)ᶜ := by
      rintro _ ⟨u, hu, rfl⟩
      by_cases hcl : f u ∈ closure Q
      · exact Or.inl (hfQ u hu hcl)
      · exact Or.inr hcl
    have hfar : (f '' Ioi r ∩ (closure Q)ᶜ).Nonempty := by
      obtain ⟨u, hu1, hu2⟩ := ((hf.hi.eventually_gt_atTop R).and (eventually_gt_atTop r)).exists
      exact ⟨f u, mem_image_of_mem f hu2, fun hcl => absurd (hQR hcl) (not_le.2 hu1)⟩
    have := (isPreconnected_Ioi.image f hf.cont.continuousOn).subset_right_of_subset_union hQo
      isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) hsub hfar
    exact Set.disjoint_left.2 fun p hp hcl => this hp hcl
  have hia := inside_lower ha h
  have hia1 := inside_upper ha h
  have T0 : Disjoint (a '' Ioi t₀) (closure Q) := by
    refine tail a ha t₀ fun u hu hcl => by_contra fun hQu => ?_
    rcases hfr _ hcl hQu with ⟨v, hv, e⟩ | ⟨v, hv, e⟩
    · exact absurd (ha.inj e) (lt_of_le_of_lt (mem_Iic.1 hv) hu).ne
    · have hW : a u ∈ W := (c.cross a hia.1 hia.2.1 hia.2.2 t₀ hz0).2 u hu
      rcases (mem_Iic.1 hv).lt_or_eq with hv' | hv'
      · have hVv := (c.cross _ hia1.1 hia1.2.1 hia1.2.2 t₁ hz1).1 v hv'
        rw [e] at hVv
        exact Set.disjoint_left.1 c.disj hVv hW
      · rw [hv', hz1, ← hz0] at e
        exact hu.ne (ha.inj e)
  have T1 : Disjoint (sh 1 a '' Ioi t₁) (closure Q) := by
    refine tail _ p1 t₁ fun u hu hcl => by_contra fun hQu => ?_
    rcases hfr _ hcl hQu with ⟨v, hv, e⟩ | ⟨v, hv, e⟩
    · have hW : sh 1 a u ∈ W := (c.cross _ hia1.1 hia1.2.1 hia1.2.2 t₁ hz1).2 u hu
      rcases (mem_Iic.1 hv).lt_or_eq with hv' | hv'
      · have hVv := (c.cross a hia.1 hia.2.1 hia.2.2 t₀ hz0).1 v hv'
        rw [e] at hVv
        exact Set.disjoint_left.1 c.disj hVv hW
      · rw [hv', hz0, ← hz1] at e
        exact hu.ne (p1.inj e)
    · exact absurd (p1.inj e) (lt_of_le_of_lt (mem_Iic.1 hv) hu).ne
  have Q0 : Q ⊆ (range a)ᶜ := by
    rintro p hp ⟨u, rfl⟩
    rcases le_or_gt u t₀ with hu | hu
    · have := hsub0 ⟨u, hu, rfl⟩
      have hc : a u ∈ upSet a' ∪ downSet a' := Or.inl (hQg hp).1
      rw [ha'.sides.2.2.2.1] at hc
      exact hc this
    · exact Set.disjoint_left.1 T0 ⟨u, hu, rfl⟩ (subset_closure hp)
  have Q1 : Q ⊆ (range (sh 1 a))ᶜ := by
    rintro p hp ⟨u, rfl⟩
    rcases le_or_gt u t₁ with hu | hu
    · have := hsub1 ⟨u, hu, rfl⟩
      have hc : sh 1 a u ∈ upSet (sh 1 a') ∪ downSet (sh 1 a') := Or.inr (hQg hp).2
      rw [p1'.sides.2.2.2.1] at hc
      exact hc this
    · exact Set.disjoint_left.1 T1 ⟨u, hu, rfl⟩ (subset_closure hp)
  have side : ∀ (f : ℝ → ℂ), ProperLine f → Q ⊆ (range f)ᶜ → Q ⊆ upSet f ∨ Q ⊆ downSet f := by
    intro f hf hQf
    rw [← hf.sides.2.2.2.1] at hQf
    exact hQc.subset_or_subset hf.sides.1 hf.sides.2.1 hf.sides.2.2.1 hQf
  refine subset_inter ?_ ?_
  · rcases side a ha Q0 with hu | hd
    · exact hu
    · exfalso
      obtain ⟨p, hcl, hpQ, hp⟩ := hne0
      rcases hfr p hcl hpQ with h0 | ⟨u, hu, rfl⟩
      · exact hp (hsub0 h0)
      have hpa : sh 1 a u ∈ range a := by
        rw [← ha.closure_up_inter]
        exact ⟨h (mem_range_self u), closure_mono hd hcl⟩
      obtain ⟨v, hv⟩ := hpa
      rcases le_or_gt v t₀ with hvt | hvt
      · exact hp (hv ▸ hsub0 ⟨v, hvt, rfl⟩)
      · exact Set.disjoint_left.1 T0 ⟨v, hvt, hv⟩ hcl
  · rcases side _ p1 Q1 with hu | hd
    swap
    · exact hd
    · exfalso
      obtain ⟨p, hcl, hpQ, hp⟩ := hne1
      rcases hfr p hcl hpQ with ⟨u, hu', rfl⟩ | h1
      swap
      · exact hp (hsub1 h1)
      have hpa : a u ∈ range (sh 1 a) := by
        rw [← p1.closure_up_inter]
        exact ⟨closure_mono hu hcl, N29_1.Above.dual ha p1 h (mem_range_self u)⟩
      obtain ⟨v, hv⟩ := hpa
      rcases le_or_gt v t₁ with hvt | hvt
      · exact hp (hv ▸ hsub1 ⟨v, hvt, rfl⟩)
      · exact Set.disjoint_left.1 T1 ⟨v, hvt, hv⟩ hcl

end IGBlueprint.Lib.N77_4StubsGeom
