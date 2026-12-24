import IGBlueprint.Lib.N11_4TfsPln
import IGBlueprint.Lib.N77_4Narrow
import IGBlueprint.Lib.N11_4RchBas

/-! # Node 11.4, the two sides of a chord: the cuts, and where the chord comes from

`Pre R K`: a closed connected set which holds the outside of the half plane and misses the far points; `Cm R K`: the component of its complement with
the far points. `base`: the outside and the two near arcs. `Rnd R a b`: the arc of the circle between the angles `a`, `b`.
`germ_in`: near `0` the chart `φ` goes into the component of the cut by the near arcs and the two OUTER arcs of the circle. -/

set_option autoImplicit false
open Set Filter Topology Metric Complex

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfs
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4
open IGBlueprint.Lib.N11_4Rba (Jnd Rim Mid)
open IGBlueprint.Lib.N11_4Awc (Low jnd_piece)
open IGBlueprint.Lib.N11_4Rch (pt_half comp_cut)

/-! ## Cuts -/

structure Pre (R : ℝ) (K : Set Sph) : Prop where
  closed : IsClosed K
  conn : IsPreconnected K
  loc : SphereRiemann.LocConn K
  low : halfᶜ ⊆ K
  far : Disjoint K (Far R)

/-- A far point. -/
def tp (R : ℝ) : Sph := pt (((|R| + 1 : ℝ) : ℂ) * I)

theorem tp_far (R : ℝ) : tp R ∈ Far R := by
  refine ⟨_, ⟨by simp; positivity, ?_⟩, rfl⟩
  rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (by positivity)]
  have := le_abs_self R; linarith

def Cm (R : ℝ) (K : Set Sph) : Set Sph := connectedComponentIn Kᶜ (tp R)

variable {R r : ℝ} {K X : Set Sph}

theorem Pre.off (h : Pre R K) (hR : 0 < R) : Off R K (Cm R K) where
  closed := h.closed
  conn := h.conn
  loc := h.loc
  low := h.low
  comp := ⟨tp R, disjoint_right.1 h.far (tp_far R), rfl⟩
  far := (far_conn hR).subset_connectedComponentIn (tp_far R) fun _ hp => disjoint_right.1 h.far hp

theorem pre_half (R : ℝ) : Pre R halfᶜ where
  closed := N15_3Acc.isClosed_compl_half
  conn := N15_3Acc.isConnected_compl_half.isPreconnected
  loc := N15_3Acc.locConn_compl_half
  low := Subset.rfl
  far := disjoint_left.2 fun _ h k => h (far_half k)

theorem Pre.add (h : Pre R K) (c : IsClosed X) (p : IsPreconnected X) (l : SphereRiemann.LocConn X) (d : Disjoint X (Far R)) (n : (K ∩ X).Nonempty) :
    Pre R (K ∪ X) where
  closed := h.closed.union c
  conn := by obtain ⟨x, h1, h2⟩ := n; exact h.conn.union x h1 h2 p
  loc := HydroTrack.locConn_union h.closed c h.loc l
  low := h.low.trans subset_union_left
  far := disjoint_union_left.2 ⟨h.far, d⟩

/-! ## The circle -/

/-- The point of the circle at the angle `θ`. -/
def cr (R θ : ℝ) : Sph := pt ⟨R * Real.cos θ, R * Real.sin θ⟩

/-- An arc of the circle. -/
def Rnd (R a b : ℝ) : Set Sph := cr R '' Icc a b

theorem cr_cont (R : ℝ) : Continuous (cr R) := by
  refine OnePoint.continuous_coe.comp ?_
  have e : (fun θ : ℝ => (⟨R * Real.cos θ, R * Real.sin θ⟩ : ℂ)) = fun θ : ℝ => ((R * Real.cos θ : ℝ) : ℂ) + ((R * Real.sin θ : ℝ) : ℂ) * I := by
    funext θ; apply Complex.ext <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin, -Complex.ofReal_mul]
  rw [e]; fun_prop

theorem cr_norm (hR : 0 < R) (θ : ℝ) : ‖value (cr R θ)‖ = R := by
  show ‖(⟨R * Real.cos θ, R * Real.sin θ⟩ : ℂ)‖ = R
  rw [Complex.norm_def, Complex.normSq_apply]
  show √(R * Real.cos θ * (R * Real.cos θ) + R * Real.sin θ * (R * Real.sin θ)) = R
  rw [show R * Real.cos θ * (R * Real.cos θ) + R * Real.sin θ * (R * Real.sin θ) = R ^ 2 by nlinarith [Real.sin_sq_add_cos_sq θ]]
  exact Real.sqrt_sq hR.le

theorem cr_re (R θ : ℝ) : (value (cr R θ)).re = R * Real.cos θ := rfl

theorem cr_inj (hR : 0 < R) : InjOn (cr R) (Icc 0 Real.pi) := fun _ ha _ hb h =>
  Real.injOn_cos ha hb (mul_left_cancel₀ hR.ne' (congrArg Complex.re (OnePoint.coe_injective h)))

theorem cr_cl (hR : 0 < R) {θ : ℝ} (h : θ ∈ Icc 0 Real.pi) : cr R θ ∈ closure half :=
  StrongMarkov.pt_mem_closure_half' (mul_nonneg hR.le (Real.sin_nonneg_of_nonneg_of_le_pi h.1 h.2))

/-- A point of the closed half plane on the circle. -/
theorem cr_surj {p : Sph} (h : p ∈ closure half) (hp : p ≠ pole) (hn : ‖value p‖ = R) : ∃ θ ∈ Icc 0 Real.pi, p = cr R θ := by
  induction p using OnePoint.rec with
  | infty => exact absurd rfl hp
  | coe z =>
    have hn : ‖z‖ = R := hn
    have hi : 0 ≤ z.im := N9_3.im_nonneg_of_mem_closure_half h
    refine ⟨z.arg, ⟨Complex.arg_nonneg_iff.2 hi, Complex.arg_le_pi z⟩, congrArg pt (Complex.ext ?_ ?_)⟩
    · show z.re = R * Real.cos z.arg; rw [← hn, Complex.norm_mul_cos_arg]
    · show z.im = R * Real.sin z.arg; rw [← hn, Complex.norm_mul_sin_arg]

theorem rnd_norm (hR : 0 < R) {a b : ℝ} {p : Sph} (h : p ∈ Rnd R a b) : ‖value p‖ = R := by
  obtain ⟨θ, -, rfl⟩ := h; exact cr_norm hR θ

theorem far_norm {p : Sph} (h : p ∈ Far R) : R < ‖value p‖ := by obtain ⟨z, hz, rfl⟩ := h; exact hz.2

theorem Pre.arc (h : Pre R K) (hR : 0 < R) {a b : ℝ} (n : (K ∩ Rnd R a b).Nonempty) : Pre R (K ∪ Rnd R a b) :=
  h.add (isCompact_Icc.image (cr_cont R)).isClosed (isPreconnected_Icc.image _ (cr_cont R).continuousOn) (N77_4Narrow.locConn_image (cr_cont R).continuousOn)
    (disjoint_left.2 fun _ h1 h2 => (far_norm h2).ne' (rnd_norm hR h1)) n

/-- A point of the half plane on the circle is a limit of far points. -/
theorem circ_far (hR : 0 < R) {p : Sph} (h : p ∈ half) (hn : ‖value p‖ = R) : p ∈ closure (Far R) := by
  obtain ⟨z, hz, rfl⟩ := h
  have hn : ‖z‖ = R := hn
  have h1 : Tendsto (fun t : ℝ => pt (((1 + t : ℝ) : ℂ) * z)) (𝓝[>] 0) (𝓝 (pt z)) := by
    have h0 : Continuous fun t : ℝ => pt (((1 + t : ℝ) : ℂ) * z) := OnePoint.continuous_coe.comp (by fun_prop)
    have h2 := (h0.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h2
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : 0 < t := ht
  have hz : 0 < z.im := hz
  refine ⟨_, ⟨?_, ?_⟩, rfl⟩
  · rw [im_ofReal_mul]; positivity
  · rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity), hn]; nlinarith

/-- Two points of an arc of the circle are joined on it. -/
theorem arc_jnd (hR : 0 < R) {V : Set Sph} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) (hV : Disjoint (Rnd R a b) V) :
    Jnd V (value (cr R a)) (value (cr R b)) :=
  jnd_piece hab (cr_cont R).continuousOn ((cr_inj hR).mono (Icc_subset_Icc ha hb))
    (fun θ _ => ⟨fun e => hR.ne' (by rw [← cr_norm hR θ, e]; exact norm_zero), OnePoint.coe_ne_infty _⟩)
    fun θ hθ => ⟨cr_cl hR ⟨ha.trans hθ.1, hθ.2.trans hb⟩, disjoint_left.1 hV ⟨θ, hθ, rfl⟩⟩

/-! ## The near arcs -/

variable {c : Side → ℝ → Sph} {u : Side → ℝ} {φ : SphereMap} {U : Set Sph}

/-- The outside of the half plane and the near arcs. -/
def base (c : Side → ℝ → Sph) (u : Side → ℝ) : Set Sph := halfᶜ ∪ NA c u .left ∪ NA c u .right

/-- The cut with the outer arcs, for finishes at the angles `A ≤ B`. -/
def full (R : ℝ) (c : Side → ℝ → Sph) (u : Side → ℝ) (A B : ℝ) : Set Sph := base c u ∪ Rnd R 0 A ∪ Rnd R B Real.pi

theorem na_base (s : Side) : NA c u s ⊆ base c u := by
  cases s
  · exact fun _ h => Or.inl (Or.inr h)
  · exact fun _ h => Or.inr h

namespace Pln
variable (P : Pln R r c u φ U)
include P

theorem na_norm {s : Side} {p : Sph} (h : p ∈ NA c u s) : ‖value p‖ ≤ R := by
  obtain ⟨t, ht, rfl⟩ := h
  rcases ht.2.eq_or_lt with h | h
  · rw [h, P.hit]
  · obtain ⟨z, hz, e⟩ := P.first s t ⟨ht.1, h⟩
    rw [← e]; exact (mem_ball_zero_iff.1 hz).le

theorem end_na (s : Side) : c s (u s) ∈ NA c u s := ⟨u s, ⟨(P.mem s).1.le, le_rfl⟩, rfl⟩

theorem end_ne (s : Side) : c s (u s) ≠ pt 0 := fun e => P.Rpos.ne' (by rw [← P.hit s, e]; exact norm_zero)

/-- The angle of the finish of a near arc. -/
theorem angle (s : Side) : ∃ θ ∈ Icc 0 Real.pi, c s (u s) = cr R θ :=
  cr_surj (P.na_cl (P.end_na s)) (P.mid (P.mem s)).2 (P.hit s)

/-- A near arc meets the circle in its finish only. -/
theorem na_circ {s : Side} {p : Sph} (h : p ∈ NA c u s) (hn : ‖value p‖ = R) : p = c s (u s) := by
  obtain ⟨t, ht, rfl⟩ := h
  rcases ht.2.eq_or_lt with h | h
  · rw [h]
  · obtain ⟨z, hz, e⟩ := P.first s t ⟨ht.1, h⟩
    rw [← e] at hn
    exact absurd (show ‖z‖ = R from hn) (mem_ball_zero_iff.1 hz).ne

theorem pre_base : Pre R (base c u) := by
  have key : ∀ {K} (s : Side), Pre R K → Pre R (K ∪ NA c u s) := fun s h => by
    have hc : ContinuousOn (c s) (Icc 0 (u s)) := (P.cont s).mono fun t ht => P.na_sub ht
    refine h.add (isCompact_Icc.image_of_continuousOn hc).isClosed (isPreconnected_Icc.image _ hc) (N77_4Narrow.locConn_image hc)
      (disjoint_left.2 fun p h1 h2 => not_lt.2 (P.na_norm h1) (far_norm h2)) ⟨pt 0, h.low zero_off, 0, ⟨le_rfl, (P.mem s).1.le⟩, P.zero s⟩
  exact key _ (key _ (pre_half R))

theorem sub_half : U ⊆ half := fun _ h => (P.sub h).1

theorem sub_base : Disjoint U (base c u) := by
  refine disjoint_left.2 fun p h hb => ?_
  have h1 : ∀ s, p ∉ NA c u s := fun s ⟨t, ht, e⟩ => (P.sub h).2 (mem_iUnion.2 ⟨s, t, P.na_sub ht, e⟩)
  rcases hb with (k | k) | k
  · exact k (P.sub_half h)
  · exact h1 _ k
  · exact h1 _ k

theorem sub_cm : U ⊆ Cm R (base c u) := by
  obtain ⟨q, h1, h2⟩ := P.far
  have D := P.pre_base.off P.Rpos
  exact D.grow P.chart.1.2.1.2.isPreconnected (fun p hp => disjoint_left.1 P.sub_base hp) h1 (D.far h2)

/-- **The two near arcs meet at `0` only.** -/
theorem only : NA c u .left ∩ NA c u .right ⊆ {pt 0} := by
  rintro p ⟨h1, h2⟩
  by_contra k
  refine P.apart (P.pre_base.off P.Rpos) na_base ?_ h1 h2 k k (Or.inl rfl)
  filter_upwards [self_mem_nhdsWithin] with z hz using P.sub_cm (P.chart.1.2.2.1.mapsTo hz)

/-- A small connected piece of the domain, where the chart comes to `0`. -/
theorem germ : ∃ X : Set Sph, IsPreconnected X ∧ X ⊆ U ∩ Dsk r ∧ X.Nonempty ∧ ∀ᶠ z in 𝓝[half] (pt 0), φ z ∈ X := by
  have h1 : ∀ᶠ z in 𝓝[half] (pt 0), φ z ∈ Dsk r := by
    have h2 : Tendsto φ (𝓝[half] (pt 0)) (𝓝 (φ (pt 0))) := (P.chart.2 _ zero_cl).mono subset_closure
    exact h2 (by rw [P.start]; exact dsk_nhds P.rpos)
  obtain ⟨W, h3, h4, h5, h6⟩ := half_local h1
  have : (𝓝[half] (pt 0)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 zero_cl
  obtain ⟨z, hz⟩ := Filter.nonempty_of_mem h4
  refine ⟨φ '' W, h5.image _ (P.chart.2.mono (h6.trans subset_closure)), ?_, ⟨_, z, hz, rfl⟩, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩; exact ⟨P.chart.1.2.2.1.mapsTo (h6 hw), h3 hw⟩
  · filter_upwards [h4] with w hw using ⟨w, hw, rfl⟩

/-- **Near `0` the chart goes into the domain between the near arcs**, whatever the order of the finishes. -/
theorem germ_in {i : Side} {A B : ℝ} (hA : 0 ≤ A) (hAB : A < B) (hB : B ≤ Real.pi) (ei : c i (u i) = cr R A) (eo : c i.opp (u i.opp) = cr R B)
    {X : Set Sph} (hX : IsPreconnected X) (hXU : X ⊆ U ∩ Dsk R) (hin : ∀ᶠ z in 𝓝[half] (pt 0), φ z ∈ X) (hne : X.Nonempty) :
    Pre R (full R c u A B) ∧ X ⊆ Cm R (full R c u A B) := by
  have hR := P.Rpos
  have dsk_n : ∀ {p}, p ∈ Dsk R → ‖value p‖ ≠ R := by rintro _ ⟨z, hz, rfl⟩; exact (mem_ball_zero_iff.1 hz).ne
  have hAK : cr R A ∈ base c u := na_base i (ei ▸ P.end_na i)
  have hBK : cr R B ∈ base c u := na_base i.opp (eo ▸ P.end_na i.opp)
  have hXb : ∀ p ∈ X, p ∉ base c u := fun p hp => disjoint_left.1 P.sub_base (hXU hp).1
  -- the inner arc
  have p₁ : Pre R (base c u ∪ Rnd R A B) := P.pre_base.arc hR ⟨_, hAK, A, ⟨le_rfl, hAB.le⟩, rfl⟩
  have pf : Pre R (full R c u A B) := (P.pre_base.arc hR ⟨_, hAK, A, ⟨hA, le_rfl⟩, rfl⟩).arc hR ⟨_, Or.inl hBK, B, ⟨le_rfl, hB⟩, rfl⟩
  refine ⟨pf, ?_⟩
  have D₁ := p₁.off hR
  have Df := pf.off hR
  obtain ⟨s, hs⟩ := hne
  have hX₁ : ∀ p ∈ X, p ∉ base c u ∪ Rnd R A B := fun p hp k => k.elim (hXb p hp) fun k => dsk_n (hXU hp).2 (rnd_norm hR k)
  have hXf : ∀ p ∈ X, p ∉ full R c u A B := fun p hp k =>
    k.elim (fun k => k.elim (hXb p hp) fun k => dsk_n (hXU hp).2 (rnd_norm hR k)) fun k => dsk_n (hXU hp).2 (rnd_norm hR k)
  -- the inner arc cuts the chord off
  have c1 : s ∉ Cm R (base c u ∪ Rnd R A B) := fun k => by
    have h1 := D₁.grow hX hX₁ hs k
    have h2 : Jnd (Cm R (base c u ∪ Rnd R A B)) (value (c i (u i))) (value (c i.opp (u i.opp))) := by
      rw [ei, eo]
      exact arc_jnd hR hA hAB.le hB (disjoint_left.2 fun p h1 h2 => D₁.off h2 (Or.inr h1))
    have h3 := P.apart D₁ (fun s => (na_base s).trans subset_union_left) (hin.mono fun z hz => h1 hz) (P.end_na .left) (P.end_na .right)
      (P.end_ne _) (P.end_ne _)
    cases i
    · exact h3 h2
    · exact h3 h2.symm
  refine Df.grow hX hXf hs (by_contra fun hn => ?_)
  set D := connectedComponentIn (full R c u A B)ᶜ s with hD
  have hsD : s ∈ D := mem_connectedComponentIn (hXf s hs)
  have Do : IsOpen D := pf.closed.isOpen_compl.connectedComponentIn
  have Dc : IsPreconnected D := isPreconnected_connectedComponentIn
  have Doff : ∀ p ∈ D, p ∉ full R c u A B := fun p hp => connectedComponentIn_subset _ _ hp
  have Dfar : Disjoint D (Far R) := disjoint_left.2 fun p h1 h2 => hn (Df.grow Dc Doff h1 (Df.far h2) hsD)
  have hd : ∀ p ∈ D, p ∈ half := fun p hp => by_contra fun k => Doff p hp (pf.low k)
  have hdn : ∀ p ∈ D, ‖value p‖ ≠ R := fun p hp k => by
    obtain ⟨q, h1, h2⟩ := mem_closure_iff.1 (circ_far hR (hd p hp) k) D Do hp
    exact disjoint_left.1 Dfar h1 h2
  have D1 : ∀ p ∈ D, p ∉ base c u ∪ Rnd R A B := fun p hp k => k.elim (fun k => Doff p hp (Or.inl (Or.inl k))) fun k => hdn p hp (rnd_norm hR k)
  have hW := P.pre_base.off hR
  have sub : Cm R (base c u) ⊆ D := by
    refine IsPreconnected.subset_of_closure_inter_subset isPreconnected_connectedComponentIn Do ⟨s, P.sub_cm (hXU hs).1, hsD⟩ ?_
    rintro x ⟨hx, hx'⟩
    by_contra hxD
    have hxb : x ∉ base c u := hW.off hx'
    have hxh : x ∈ half := hW.sub hx'
    have hxc : ‖value x‖ = R ∧ x ∉ Rnd R A B := by
      have hin : ∀ a ∈ Icc 0 Real.pi, x = cr R a → x ∈ Rnd R A B → a ∈ Icc A B := by
        rintro a ha e ⟨b, hb, e'⟩
        rwa [cr_inj hR ha ⟨hA.trans hb.1, hb.2.trans hB⟩ (e.symm.trans e'.symm)]
      rcases comp_cut ⟨s, hXf s hs, rfl⟩ hx hxD with (k | ⟨a, ha, e⟩) | ⟨a, ha, e⟩
      · exact absurd k hxb
      · refine ⟨by rw [← e]; exact cr_norm hR a, fun k => hxb ?_⟩
        have := hin a ⟨ha.1, ha.2.trans (hAB.le.trans hB)⟩ e.symm k
        rw [← e, le_antisymm ha.2 this.1]; exact hAK
      · refine ⟨by rw [← e]; exact cr_norm hR a, fun k => hxb ?_⟩
        have := hin a ⟨hA.trans (hAB.le.trans ha.1), ha.2⟩ e.symm k
        rw [← e, le_antisymm this.2 ha.1]; exact hBK
    set Q := connectedComponentIn (base c u ∪ Rnd R A B)ᶜ s with hQ
    have hDQ : D ⊆ Q := Dc.subset_connectedComponentIn hsD D1
    have hxQ : x ∈ Q := by_contra fun k => (comp_cut ⟨s, hX₁ s hs, rfl⟩ (closure_mono hDQ hx) k).elim hxb hxc.2
    obtain ⟨q, h1, h2⟩ := mem_closure_iff.1 (circ_far hR hxh hxc.1) Q p₁.closed.isOpen_compl.connectedComponentIn hxQ
    exact c1 (D₁.grow isPreconnected_connectedComponentIn (fun p hp => connectedComponentIn_subset _ _ hp) h1 (D₁.far h2) (mem_connectedComponentIn (hX₁ s hs)))
  exact disjoint_left.1 Dfar (sub (hW.far (tp_far R))) (tp_far R)

end Pln
end IGBlueprint.Lib.N11_4Tfs
