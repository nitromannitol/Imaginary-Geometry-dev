import IGBlueprint.Lib.N11_4GeoWitness
import IGBlueprint.Lib.N11_4GeoCell
import IGBlueprint.Lib.N11_4ApartGeom

/-!
# Routes for several labels at once

Given finitely many boxes, tubes and chords using them, whose boxes, chords and sets of recorded
crossings are apart after moving each by its own offset, there are reference completions of any
recorded crossings which are apart from one another and from the other crossings, with one margin `δ`.
The completion of a label is a connector in its box followed by the slightly rotated exterior arc of
its chord.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric
open scoped Real

attribute [local irreducible] IGBlueprint.sdist

namespace IGBlueprint.Lib.N11_4Rs

open IGBlueprint N11_4Md

local notation "I" => unitInterval

/-- A set moved towards the end `e` by `t`. -/
def shift (e : End) (t : ℝ) (S : Set Sph) : Set Sph := dilation (Real.exp (e.sign * t)) '' S

theorem dil_zero (a : ℝ) : dilation a (pt 0) = pt 0 := by
  change pt ((a : ℂ) * 0) = pt 0
  rw [mul_zero]

theorem dil_pole (a : ℝ) : dilation a pole = pole := rfl

theorem dil_injective {a : ℝ} (ha : 0 < a) : Function.Injective (dilation a) := by
  intro x y h
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe w => exact absurd h.symm (OnePoint.coe_ne_infty _)
  | coe z =>
    induction y using OnePoint.rec with
    | infty => exact absurd h (OnePoint.coe_ne_infty _)
    | coe w =>
      have h' : (a : ℂ) * z = (a : ℂ) * w := OnePoint.coe_injective h
      exact congrArg pt (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ha.ne') h')

theorem turn_pt0 (e : End) : e.turn (pt 0) = pt 0 ∨ e.turn (pt 0) = pole := by
  cases e
  · exact Or.inl rfl
  · refine Or.inr ?_
    change exchange (pt 0) = pole
    exact N17_2Ends.exchange_pt_zero

theorem dil_turn0 (a : ℝ) (e : End) : dilation a (e.turn (pt 0)) = e.turn (pt 0) := by
  rcases turn_pt0 e with h | h <;> rw [h]
  · exact dil_zero a
  · exact dil_pole a

theorem push_turn0 (η : ℝ) (e : End) : N11_4Pu.push η (e.turn (pt 0)) = e.turn (pt 0) := by
  rcases turn_pt0 e with h | h <;> rw [h]
  · exact N11_4Pu.push_zero η
  · exact N11_4Pu.push_pole η

theorem shift_push (e : End) (t η : ℝ) (S : Set Sph) :
    shift e t (N11_4Pu.push η '' S) = N11_4Pu.push η '' shift e t S := by
  unfold shift
  rw [image_image, image_image]
  refine image_congr fun x _ => ?_
  exact (N11_4Pu.push_dilation (Real.exp_pos _) η x).symm

theorem shift_half (e : End) (t : ℝ) {S : Set Sph} (h : S ⊆ closure half) :
    shift e t S ⊆ closure half := by
  refine (image_mono h).trans ?_
  refine (image_closure_subset_closure_image (N11_4Apart.dil_cont _)).trans (closure_mono ?_)
  rintro _ ⟨x, ⟨z, hz, rfl⟩, rfl⟩
  exact ⟨_, mul_pos (Real.exp_pos (e.sign * t)) hz |>.trans_eq (Complex.im_ofReal_mul _ _).symm, rfl⟩

/-- What one label needs for its route. -/
structure Ready (e : End) (B : EndBox) (T : Tube) (a : Curve) (K : Set Curve) (U : Set Sph) :
    Prop where
  emb : IsOpenEmbedding B.F
  area : B.area ⊆ half
  tube : T.valid
  first : ∀ ρ < (1 / 2 : ℝ), B.F '' N11_4Ro.square ρ ⊆ T.patch 0
  later : ∀ i, 1 ≤ i → i < T.n → ∀ ρ < (1 / 2 : ℝ), Disjoint (T.patch i) (B.F '' N11_4Ro.square ρ)
  chord : halfChord a
  simple : a.Simple
  passes : B.passes (e.outward a)
  follows : T.follows (B.toV (e.outward a)).rev
  crossing : B.crossing (e.outward a) ∈ K
  member : ∀ x ∈ K, x.start ∈ B.v ∧
    x.trace ⊆ B.F '' {z ∈ EndBox.frame | z.re ∈ Icc 0 2 ∧ |z.im| ≤ 1 / 2} ∧ x.trace ⊆ U
  closed : IsClosed U

/-- The labels of two routes are apart. -/
structure Sep (e : End) (s t : ℝ) (B B' : EndBox) (a a' : Curve) (U U' : Set Sph) : Prop where
  boxes : Disjoint (shift e s B.area) (shift e t B'.area)
  boxSet : Disjoint (shift e s B.area) (shift e t U')
  boxChord : Disjoint (shift e s B.area) (shift e t a'.trace)
  chordSet : Disjoint (shift e s a.trace) (shift e t U')
  chords : shift e s a.trace ∩ shift e t a'.trace ⊆ {e.turn (pt 0), e.turn pole}

/-- The exterior arc of a chord which passes the box. -/
theorem exterior_arc {e : End} {B : EndBox} {T : Tube} {a : Curve} {K : Set Curve} {U : Set Sph}
    (h : Ready e B T a K U) :
    let g := B.toV (e.outward a)
    g.Simple ∧ g.trace ⊆ a.trace ∧ g.trace ⊆ closure half ∧
      (∀ s ∈ Ioc (0 : ℝ) 1, g.run s ≠ pt 0 ∧ g.run s ≠ pole) ∧ g.start = e.turn (pt 0) ∧
      e.turn pole ∉ g.trace ∧
      ∀ ρ ∈ Ioo (0 : ℝ) 2, g.finish ∈ B.F '' interior (N11_4Ro.square ρ) := by
  intro g
  set d := e.outward a with hd
  have hds : d.Simple := N11_4Ce.simple_outward e h.simple
  have hB : B.valid := by
    refine ⟨h.emb.continuous.continuousOn, h.emb.injective.injOn, h.area⟩
  have htr : d.trace = a.trace := by
    rw [hd, N11_4Ar.outward_eq, N5_2.trace_ofFun (N11_4Ar.run_flip_cont e a)]
    have himg : N11_4Ar.flip e '' I = I := by
      refine Subset.antisymm (N11_4Ar.flip_maps e).image_subset fun x hx => ?_
      exact ⟨N11_4Ar.flip e x, N11_4Ar.flip_maps e hx, N11_4Ar.flip_flip e x⟩
    change _ = a.run '' I
    conv_rhs => rw [← himg]
    rw [image_image]
  have hhalf : a.trace ⊆ closure half := h.chord.2.2
  have hends : d.run 0 = e.turn (pt 0) ∧ d.run 1 = e.turn pole := by
    have h1 := N11_3Fin.ends_ofFun (N11_4Ar.run_flip_cont e a)
    rw [← N11_4Ar.outward_eq, ← hd] at h1
    have h2 : d.start = e.turn (pt 0) ∧ d.finish = e.turn pole := by
      rw [h1.1, h1.2]
      cases e
      · exact ⟨h.chord.1, h.chord.2.1⟩
      · have e0 : N11_4Ar.flip .top 0 = 1 := by
          change 1 - (0 : ℝ) = 1
          ring
        have e1 : N11_4Ar.flip .top 1 = 0 := by
          change 1 - (1 : ℝ) = 0
          ring
        rw [e0, e1]
        refine ⟨?_, ?_⟩
        · change a.finish = exchange (pt 0)
          rw [h.chord.2.1]
          exact N17_2Ends.exchange_pt_zero.symm
        · change a.start = exchange pole
          rw [h.chord.1]
          exact N17_2Ends.exchange_pole.symm
    exact h2
  have hturn : ∀ q : Sph, q = e.turn (pt 0) ∨ q = e.turn pole → q ∉ half := by
    rintro q hq ⟨z, hz, rfl⟩
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact lt_irrefl (0 : ℝ) hz
    have h0 : (pt z : Sph) ≠ pt 0 := fun he => hz0 (OnePoint.coe_injective he)
    have h1 : (pt z : Sph) ≠ pole := OnePoint.coe_ne_infty _
    have key : pt z = pt 0 ∨ pt z = pole := by
      cases e
      · exact hq
      · rcases hq with hq | hq
        · exact Or.inr (hq.trans N17_2Ends.exchange_pt_zero)
        · exact Or.inl (hq.trans N17_2Ends.exchange_pole)
    exact key.elim h0 h1
  obtain ⟨T', σ, c, -, -⟩ := N11_3Fin.exists_cut hB d
  have hσI : σ ∈ I := ⟨c.σ_mem.1, c.σ_mem.2.trans c.T_mem.2⟩
  have hg : g = N11_3Fin.seg d.run 0 σ := c.toV
  have hdc := N11_3Fin.run_cont d
  have hgends := N11_3Fin.seg_ends hdc N11_3Fin.I0 hσI
  have hfin : g.finish = d.run σ := by rw [hg]; exact hgends.2
  have hstart : g.start = e.turn (pt 0) := by rw [hg, hgends.1, hends.1]
  have hfv : d.run σ ∈ B.v := hfin ▸ h.passes.1.1
  have varea : ∀ q ∈ B.v, q ∈ half := by
    rintro q ⟨z, ⟨hz, -⟩, rfl⟩
    exact h.area ⟨z, hz, rfl⟩
  have hσ0 : 0 < σ := by
    refine lt_of_le_of_ne hσI.1 fun h0 => ?_
    rw [← h0, hends.1] at hfv
    exact hturn _ (Or.inl rfl) (varea _ hfv)
  have hσ1 : σ < 1 := by
    refine lt_of_le_of_ne hσI.2 fun h1 => ?_
    rw [h1, hends.2] at hfv
    exact hturn _ (Or.inr rfl) (varea _ hfv)
  have hmem : ∀ s ∈ I, σ * s ∈ I := fun s hs =>
    ⟨mul_nonneg hσ0.le hs.1, mul_le_one₀ hσI.2 hs.1 hs.2⟩
  have hGi : InjOn (fun x => d.run (0 + (σ - 0) * x)) I := by
    intro x hx y hy hxy
    change d.run (0 + (σ - 0) * x) = d.run (0 + (σ - 0) * y) at hxy
    simp only [sub_zero, zero_add] at hxy
    exact mul_left_cancel₀ hσ0.ne' (hds (hmem x hx) (hmem y hy) hxy)
  obtain ⟨θ, θm, -, θI, θ0, -, -, θr⟩ :=
    N11_4Ar.run_ofFun_inj (N11_3Fin.seg_cont hdc N11_3Fin.I0 hσI) hGi
  have hrun : ∀ s ∈ I, g.run s = d.run (σ * θ s) := by
    intro s hs
    have : g.run s = d.run (0 + (σ - 0) * θ s) := by
      rw [hg]
      exact θr s hs
    rw [this, sub_zero, zero_add]
  have hgtr : g.trace = d.run '' Icc 0 σ := by
    rw [hg, N11_3Fin.seg_trace hdc N11_3Fin.I0 hσI, uIcc_of_le hσI.1]
  have hsubd : g.trace ⊆ d.trace := by
    rw [hgtr]
    exact image_mono (Icc_subset_Icc le_rfl hσI.2)
  refine ⟨?_, htr ▸ hsubd, fun q hq => hhalf (htr ▸ hsubd hq), ?_, hstart, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [hrun x hx, hrun y hy] at hxy
    exact θm.injOn hx hy
      (mul_left_cancel₀ hσ0.ne' (hds (hmem _ (θI hx)) (hmem _ (θI hy)) hxy))
  · intro s hs
    have hsI : s ∈ I := ⟨hs.1.le, hs.2⟩
    have hθ : 0 < θ s := θ0 ▸ θm N11_3Fin.I0 hsI hs.1
    have hθI := θI hsI
    rw [hrun s hsI]
    have h0 : d.run (σ * θ s) ≠ d.run 0 := fun he =>
      (mul_pos hσ0 hθ).ne' (hds (hmem _ hθI) N11_3Fin.I0 he)
    have h1 : d.run (σ * θ s) ≠ d.run 1 := fun he => by
      have h2 := hds (hmem _ hθI) N11_3Fin.I1 he
      have h3 : σ * θ s ≤ σ := mul_le_of_le_one_right hσ0.le hθI.2
      linarith
    rw [hends.1] at h0
    rw [hends.2] at h1
    cases e
    · exact ⟨h0, h1⟩
    · change _ ≠ exchange (pt 0) at h0
      change _ ≠ exchange pole at h1
      rw [N17_2Ends.exchange_pt_zero] at h0
      rw [N17_2Ends.exchange_pole] at h1
      exact ⟨h1, h0⟩
  · rw [hgtr]
    rintro ⟨s, hs, he⟩
    rw [← hends.2] at he
    have h2 := hds ⟨hs.1, hs.2.trans hσI.2⟩ N11_3Fin.I1 he
    have := hs.2
    linarith
  · intro ρ hρ
    have hcross : (B.crossing d).start = d.run σ := by
      rw [c.cross]
      exact (N11_3Fin.seg_ends hdc hσI c.T_mem).1
    obtain ⟨-, hthin, -⟩ := h.member _ h.crossing
    rw [← hd] at hthin
    have hs : d.run σ ∈ (B.crossing d).trace := by
      rw [← hcross]
      exact ⟨0, N11_3Fin.I0, rfl⟩
    obtain ⟨z, ⟨hzf, -, hzi⟩, hz⟩ := hthin hs
    obtain ⟨w, ⟨hwf, hw0⟩, hw⟩ := hfv
    obtain rfl : w = z := h.emb.injective (hw.trans hz.symm)
    have hre : w.re = 0 := hw0
    rw [hfin, ← hz]
    refine mem_image_of_mem _ ?_
    have hopen : {q : ℂ | q.re ∈ Ioo (-1) ρ ∧ |q.im| < 1} ⊆ interior (N11_4Ro.square ρ) := by
      refine interior_maximal (fun q hq => ⟨⟨hq.1.1.le, hq.1.2.le⟩, hq.2.le⟩) ?_
      exact (isOpen_Ioo.preimage Complex.continuous_re).inter
        (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
    refine hopen ⟨⟨?_, ?_⟩, hzi.trans_lt (by norm_num)⟩
    · rw [hre]; norm_num
    · rw [hre]; exact hρ.1

theorem exists_routes {ι : Type*} [Finite ι] (e : End) (τ : ι → ℝ) (B : ι → EndBox) (T : ι → Tube)
    (a : ι → Curve) (U : ι → Set Sph) (K : ι → Set Curve)
    (h : ∀ k, Ready e (B k) (T k) (a k) (K k) (U k))
    (hsep : ∀ k k', k ≠ k' → Sep e (τ k) (τ k') (B k) (B k') (a k) (a k') (U k) (U k')) :
    ∃ δ > 0, ∀ y : ι → Curve, (∀ k, y k ∈ K k) → ∃ r : ι → Curve,
      (∀ k, (r k).start = (y k).start ∧ (r k).finish = e.turn (pt 0) ∧ (r k).Simple ∧
        (r k).openTrace ⊆ half ∧ (r k).trace ∩ (y k).trace ⊆ {(y k).start} ∧
        (B k).exterior (r k).rev ∧
        ∃ s, (T k).division s ∧ ∀ i, i < (T k).n → ∀ z ∈ ((r k).part (s i) (s (i + 1))).trace,
          sBall z δ ∩ closure half ⊆ (T k).patch i) ∧
      ∀ k k', k ≠ k' →
        shift e (τ k) (r k).trace ∩ shift e (τ k') (r k').trace ⊆ {e.turn (pt 0)} ∧
        Disjoint (shift e (τ k) (r k).trace) (shift e (τ k') (y k').trace) := by
  classical
  set g : ι → Curve := fun k => (B k).toV (e.outward (a k)) with hg
  have garc := fun k => exterior_arc (h k)
  have rho : ∀ k, ∃ ρ ∈ Ico (1 / 4 : ℝ) (1 / 2),
      Disjoint (g k).trace ((B k).F '' {z ∈ EndBox.frame | ρ ≤ z.re ∧ |z.im| ≤ 2}) := fun k =>
    N11_4Wi.slack (h k).emb (h k).passes.1.2
  choose ρ hρ hext using rho
  have div := fun k => N11_4Wi.division_of_follows_rev (garc k).1 (h k).follows
  choose t t0 tn hanti hsub using div
  have wit := fun k => N11_4Wi.route_of_witness (B k) (h k).emb (T k) (h k).tube (h k).tube.2 (g k)
    (garc k).1 (garc k).2.2.1 (garc k).2.2.2.1
    ((garc k).2.2.2.2.1 ▸ turn_pt0 e) (ρ := ρ k) (by linarith [(hρ k).1]) (hρ k).2 (hext k)
    ((garc k).2.2.2.2.2.2 (ρ k) ⟨by linarith [(hρ k).1], by linarith [(hρ k).2]⟩) (h k).area
    (t k) (t0 k) (tn k) (hanti k) (hsub k) ((h k).first _ (hρ k).2)
    (fun i hi hin => (h k).later i hi hin _ (hρ k).2)
  -- the pushed arcs stay away from the other labels
  have gcpt : ∀ k, IsCompact (shift e (τ k) (g k).trace) := fun k =>
    (isCompact_Icc.image_of_continuousOn (N11_3Fin.run_cont (g k))).image (N11_4Apart.dil_cont _)
  have acpt : ∀ k, IsCompact (B k).area := fun k =>
    N11_4Md.frame_compact.image_of_continuousOn (h k).emb.continuous.continuousOn
  have ghalf : ∀ k, shift e (τ k) (g k).trace ⊆ closure half := fun k =>
    shift_half e _ (garc k).2.2.1
  have away : ∀ k k', k ≠ k' → ∀ᶠ η in 𝓝[>] (0 : ℝ),
      MapsTo (N11_4Pu.push η) (shift e (τ k) (g k).trace)
        (shift e (τ k') (B k').area ∪ shift e (τ k') (U k'))ᶜ := by
    intro k k' hk
    have S := hsep k k' hk
    have hgs : shift e (τ k) (g k).trace ⊆ shift e (τ k) (a k).trace := image_mono (garc k).2.1
    refine N11_4Wi.push_into (gcpt k) ?_ ?_ (ghalf k)
    · refine (IsClosed.union ?_ ?_).isOpen_compl
      · exact ((acpt k').image (N11_4Apart.dil_cont _)).isClosed
      · exact ((h k').closed.isCompact.image (N11_4Apart.dil_cont _)).isClosed
    · intro q hq hc
      rcases hc with hc | hc
      · exact Set.disjoint_left.1 (hsep k' k (Ne.symm hk)).boxChord hc (hgs hq)
      · exact Set.disjoint_left.1 S.chordSet (hgs hq) hc
  have small : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ k k', k ≠ k' →
      MapsTo (N11_4Pu.push η) (shift e (τ k) (g k).trace)
        (shift e (τ k') (B k').area ∪ shift e (τ k') (U k'))ᶜ := by
    refine eventually_all.2 fun k => eventually_all.2 fun k' => ?_
    by_cases hk : k = k'
    · exact Filter.Eventually.of_forall fun _ h' => absurd hk h'
    · exact (away k k' hk).mono fun _ h' _ => h'
  have pos : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η := self_mem_nhdsWithin
  obtain ⟨η, ⟨hwit, hsmall⟩, hη⟩ := (((eventually_all.2 wit).and small).and pos).exists
  have hηπ : ∀ k : ι, η < Real.pi / 2 := fun k => (hwit k).1
  have routes := fun k => (hwit k).2.2
  choose δ hδ R using routes
  obtain ⟨δ0, hδ0, hδle⟩ : ∃ δ0 > 0, ∀ k, δ0 ≤ δ k := by
    cases isEmpty_or_nonempty ι with
    | inl h' => exact ⟨1, one_pos, fun k => (h'.false k).elim⟩
    | inr h' =>
      obtain ⟨k0, hk0⟩ := Finite.exists_min δ
      exact ⟨δ k0, hδ k0, hk0⟩
  refine ⟨δ0, hδ0, fun y hy => ?_⟩
  have pick := fun k => R k (y k) ((h k).member _ (hy k)).1 ((h k).member _ (hy k)).2.1
  choose r r1 r2 r3 r4 r5 r6 r7 s r8 r9 using pick
  refine ⟨r, fun k => ⟨r1 k, (r2 k).trans (garc k).2.2.2.2.1, r3 k, r4 k, r5 k, r6 k, s k, r8 k,
    fun i hi z hz => ?_⟩, fun k k' hk => ?_⟩
  · refine Subset.trans (inter_subset_inter_left _ fun w hw => ?_) (r9 k i hi z hz)
    exact lt_of_lt_of_le (α := ℝ) hw (hδle k)
  -- the pieces of a moved route
  have sqarea : ∀ k, (B k).F '' N11_4Ro.square (ρ k) ⊆ (B k).area := fun k =>
    image_mono (N11_4Ro.square_frame (by linarith [(hρ k).2]))
  have pieces : ∀ k, shift e (τ k) (r k).trace ⊆
      shift e (τ k) (B k).area ∪ N11_4Pu.push η '' shift e (τ k) (g k).trace := by
    intro k
    refine (image_mono (r7 k)).trans ?_
    rw [image_union]
    refine union_subset_union (image_mono (sqarea k)) ?_
    have : ((g k).map (N11_4Pu.push η)).trace = N11_4Pu.push η '' (g k).trace :=
      N30_2Trace.trace_map (g k) (N11_4Pu.continuous_push η)
    rw [this]
    exact (shift_push e (τ k) η (g k).trace).subset
  have pbox : ∀ k k', k ≠ k' → Disjoint (N11_4Pu.push η '' shift e (τ k) (g k).trace)
      (shift e (τ k') (B k').area ∪ shift e (τ k') (U k')) := by
    intro k k' hk
    rw [Set.disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ hc
    exact hsmall k k' hk hq hc
  refine ⟨?_, ?_⟩
  · rintro q ⟨hq, hq'⟩
    rcases pieces k hq with hb | hp
    · rcases pieces k' hq' with hb' | hp'
      · exact (Set.disjoint_left.1 (hsep k k' hk).boxes hb hb').elim
      · exact (Set.disjoint_left.1 (pbox k' k (Ne.symm hk)) hp' (Or.inl hb)).elim
    · rcases pieces k' hq' with hb' | hp'
      · exact (Set.disjoint_left.1 (pbox k k' hk) hp (Or.inl hb')).elim
      · obtain ⟨u, hu, rfl⟩ := hp
        obtain ⟨u', hu', he⟩ := hp'
        have : u' = u := N11_4Pu.push_injOn hη.le (hηπ k) (ghalf k' hu') (ghalf k hu) he
        subst this
        have hmem : u' ∈ ({e.turn (pt 0), e.turn pole} : Set Sph) :=
          (hsep k k' hk).chords ⟨image_mono (garc k).2.1 hu, image_mono (garc k').2.1 hu'⟩
        rcases hmem with rfl | hpole
        · exact push_turn0 η e
        · rw [mem_singleton_iff] at hpole
          obtain ⟨v, hv, hvu⟩ := hu
          have hfix : dilation (Real.exp (e.sign * τ k)) (e.turn pole) = e.turn pole := by
            cases e
            · rfl
            · change dilation _ (exchange pole) = exchange pole
              rw [N17_2Ends.exchange_pole]
              exact dil_zero _
          have : v = e.turn pole :=
            dil_injective (Real.exp_pos _) (hvu.trans (hpole.trans hfix.symm))
          exact ((garc k).2.2.2.2.2.1 (this ▸ hv)).elim
  · have hy' : shift e (τ k') (y k').trace ⊆ shift e (τ k') (U k') :=
      image_mono ((h k').member _ (hy k')).2.2
    refine Disjoint.mono_left (pieces k) (Disjoint.mono_right hy' ?_)
    refine Set.disjoint_union_left.2 ⟨(hsep k k' hk).boxSet, ?_⟩
    exact (pbox k k' hk).mono_right subset_union_right

end IGBlueprint.Lib.N11_4Rs
