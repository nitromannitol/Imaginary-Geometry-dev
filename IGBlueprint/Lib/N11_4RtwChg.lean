import IGBlueprint.Lib.N11_4RtwShp
import IGBlueprint.Lib.N11_4Rdm2Wish

/-! # Node 11.4: two chords after the same path agree where their flanks match

`Pairing`: two `Site`s with the same path `P`, tip and readings, whose regions agree in the open window `Z` and whose flanks match there; `P` is
inside `Z` or off it. Then the change of charts extends to the line over `Z` as a strictly increasing real function (`mono`) which keeps the
side and the reading: `agrees` and `InOrder`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex
open scoped Real Classical

namespace IGBlueprint.Lib.N11_4Rtw
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2

variable {F G : Side → Curve} {P : Set Sph} {d e : ChordData} {tip : Sph} {ρ : Side → ℝ} {Z : Set Sph}

theorem Site.region_off (h : Site F P d tip ρ) {q : Sph} (hq : q ∈ d.region) : q ∉ (⋃ s, (F s).trace) ∪ P := by
  obtain ⟨z, -, e⟩ := h.comp
  rw [e] at hq
  exact (connectedComponentIn_subset _ _ hq).2

theorem real_off (x : ℝ) : realPt x ∉ half := by
  rintro ⟨z, hz, h⟩
  have e : z = (x : ℂ) := OnePoint.coe_injective h
  have h1 : 0 < z.im := hz
  rw [e, Complex.ofReal_im] at h1
  exact lt_irrefl _ h1

/-- The boundary goes to the boundary. -/
theorem Site.edge (h : Site F P d tip ρ) {u : Sph} (hu : u ∈ closure half) (hn : u ∉ half) : d.f u ∉ d.region := fun hr => by
  rcases N11_4F.boundary_cases hu hn with rfl | rfl | ⟨s, y, hy, rfl⟩
  · exact h.region_off hr (Or.inr (by rw [show d.f (pt 0) = tip from h.launch]; exact h.tipP))
  · exact pole_off (h.good.2.2 (h.goal ▸ hr))
  · exact h.region_off hr ((h.banks s ⟨_, ⟨y, hy, rfl⟩, rfl⟩).imp (fun h1 => mem_iUnion.2 ⟨s, h1⟩) id)

/-- Two chords after the same path, in the window `Z`. -/
structure Pairing (F G : Side → Curve) (P : Set Sph) (d e : ChordData) (tip : Sph) (ρ : Side → ℝ) (Z : Set Sph) : Prop where
  a : Site F P d tip ρ
  b : Site G P e tip ρ
  op : IsOpen Z
  reg : d.region ∩ Z = e.region ∩ Z
  same : ∀ s, OrderedMatch Z (F s) (G s)
  side : P ⊆ Z ∨ Disjoint P Z

theorem match_symm {Z : Region} {c d : Curve} (h : OrderedMatch Z c d) : OrderedMatch Z d c := by
  obtain ⟨u, hu⟩ := h
  refine ⟨u.symm, fun t ht => ?_⟩
  have h1 := hu (u.symm t)
  rw [OrderIso.apply_symm_apply] at h1
  exact (h1 ht.symm).symm

namespace Pairing

theorem symm (h : Pairing F G P d e tip ρ Z) : Pairing G F P e d tip ρ Z :=
  ⟨h.b, h.a, h.op, h.reg.symm, fun s => match_symm (h.same s), h.side⟩

/-- The change of charts from `d` to `e`, up to the boundary over `Z`. -/
structure Chg (d e : ChordData) (Z : Set Sph) (φ : SphereMap) : Prop where
  cl : ∀ q ∈ closure half, d.f q ∈ Z → φ q ∈ closure half
  eq : ∀ q ∈ closure half, d.f q ∈ Z → e.f (φ q) = d.f q
  ins : ∀ q ∈ half, d.f q ∈ Z → φ q ∈ half ∧ φ q = InverseOn e.f half (d.f q)
  cont : ContinuousOn φ {q ∈ closure half | d.f q ∈ Z}

theorem exists_chg (h : Pairing F G P d e tip ρ Z) : ∃ φ, Chg d e Z φ := by
  have hd := h.a.good
  have he := h.b.good
  have near : ∀ q ∈ closure half, d.f q ∈ Z → ∀ᶠ z in 𝓝[half] q, d.f z ∈ e.region := fun q hq hZ => by
    have h1 : Tendsto d.f (𝓝[half] q) (𝓝 (d.f q)) := (hd.2.1.2 q hq).tendsto.mono_left (nhdsWithin_mono _ subset_closure)
    filter_upwards [h1 (h.op.mem_nhds hZ), self_mem_nhdsWithin] with z h2 h3
    exact (h.reg.subset ⟨⟨z, h3, rfl⟩, h2⟩).1
  obtain ⟨φ, c, eq, m1, m2, -⟩ := N11_4.chart_change he.2.1 he.2.2 hd.2.1.2 (fun z hz => hd.2.1.1.2.2.2.2 z hz.1 fun h1 =>
      pole_off (h1 ▸ hd.2.2 ⟨_, hz.1, rfl⟩)) (S := {q ∈ closure half | d.f q ∈ Z}) (fun q hq => hq.1) fun q hq => near q hq.1 hq.2
  refine ⟨φ, fun q h1 h2 => m2 ⟨h1, h2⟩, fun q h1 h2 => eq (Or.inl ⟨h1, h2⟩), fun q h1 h2 => ?_, c.mono subset_union_left⟩
  have h3 : d.f q ∈ e.region := (h.reg.subset ⟨⟨q, h1, rfl⟩, h2⟩).1
  have h4 := m1 ⟨h1, h3⟩
  obtain ⟨h5, h6⟩ := N14_1.inverseOn_spec (f := e.f) (K := half) (y := d.f q) h3
  exact ⟨h4, he.2.1.1.2.2.1.injOn h4 h5 ((eq (Or.inr ⟨h1, h3⟩)).trans h6.symm)⟩

/-- The limits at the boundary. -/
theorem Chg.lim {φ : SphereMap} (c : Chg d e Z φ) (hd : d.good) (hZ : IsOpen Z) {u : Sph} (hu : u ∈ closure half) (hu' : d.f u ∈ Z) :
    (∀ᶠ z in 𝓝[half] u, d.f z ∈ Z) ∧ Tendsto φ (𝓝[half] u) (𝓝 (φ u)) ∧ Tendsto (InverseOn e.f half ∘ d.f) (𝓝[half] u) (𝓝 (φ u)) := by
  have h1 : Tendsto d.f (𝓝[half] u) (𝓝 (d.f u)) := (hd.2.1.2 u hu).tendsto.mono_left (nhdsWithin_mono _ subset_closure)
  have h2 : ∀ᶠ z in 𝓝[half] u, d.f z ∈ Z := h1 (hZ.mem_nhds hu')
  have h3 : Tendsto φ (𝓝[half] u) (𝓝 (φ u)) := (c.cont u ⟨hu, hu'⟩).tendsto.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.2 (by
    filter_upwards [h2, self_mem_nhdsWithin] with z h3 h4 using ⟨subset_closure h4, h3⟩)))
  refine ⟨h2, h3, h3.congr' ?_⟩
  filter_upwards [h2, self_mem_nhdsWithin] with z h4 h5 using (c.ins z h5 h4).2

/-- The two changes of charts are inverse to one another. -/
theorem Chg.back {φ φ' : SphereMap} (c : Chg d e Z φ) (c' : Chg e d Z φ') (hd : d.good) (hZ : IsOpen Z) {u : Sph} (hu : u ∈ closure half)
    (hu' : d.f u ∈ Z) : φ' (φ u) = u := by
  obtain ⟨h1, h2, -⟩ := c.lim hd hZ hu hu'
  have hv : e.f (φ u) ∈ Z := by rw [c.eq u hu hu']; exact hu'
  have h3 : Tendsto φ (𝓝[half] u) (𝓝[{q ∈ closure half | e.f q ∈ Z}] (φ u)) := tendsto_nhdsWithin_iff.2 ⟨h2, by
    filter_upwards [h1, self_mem_nhdsWithin] with z h4 h5
    exact ⟨subset_closure (c.ins z h5 h4).1, by rw [c.eq z (subset_closure h5) h4]; exact h4⟩⟩
  have h4 := (c'.cont (φ u) ⟨c.cl u hu hu', hv⟩).tendsto.comp h3
  have : (𝓝[half] u).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hu
  refine tendsto_nhds_unique (h4.congr' ?_) (tendsto_id.mono_left nhdsWithin_le_nhds)
  filter_upwards [h1, self_mem_nhdsWithin] with z h5 h6
  have h7 := c.ins z h6 h5
  have h8 : e.f (φ z) = d.f z := c.eq z (subset_closure h6) h5
  have h9 := c'.ins (φ z) h7.1 (by rw [h8]; exact h5)
  have h10 := c'.eq (φ z) (subset_closure h7.1) (by rw [h8]; exact h5)
  exact hd.2.1.1.2.2.1.injOn h9.1 h6 (h10.trans h8)

variable (h : Pairing F G P d e tip ρ Z) {φ : SphereMap} (c : Chg d e Z φ)
include h c

theorem bdry {u : Sph} (hu : u ∈ closure half) (hn : u ∉ half) (hZ : d.f u ∈ Z) : φ u ∉ half := fun h1 =>
  h.a.edge hu hn (h.reg.superset ⟨⟨φ u, h1, c.eq u hu hZ⟩, hZ⟩).1

/-- The change of charts on the line. -/
theorem on_line : ∃ ψ : ℝ → ℝ, ContinuousOn ψ {x | d.f (realPt x) ∈ Z} ∧ ∀ x, d.f (realPt x) ∈ Z → φ (realPt x) = realPt (ψ x) := by
  have rn : ∀ x : ℝ, realPt x ∉ half := real_off
  have key : ∀ x, d.f (realPt x) ∈ Z → ∃ y : ℝ, φ (realPt x) = realPt y := fun x hx => by
    have h1 := h.bdry c (real_cl x) (rn x) hx
    rcases N11_4F.boundary_cases (c.cl _ (real_cl x) hx) h1 with h2 | h2 | ⟨s, y, -, h2⟩
    · exact ⟨0, h2.trans zero_real⟩
    · refine absurd ?_ (h.a.not_pole x)
      rw [← c.eq _ (real_cl x) hx, h2]; exact h.b.goal
    · exact ⟨y, h2⟩
  have e1 : ∀ x, d.f (realPt x) ∈ Z → φ (realPt x) = realPt (value (φ (realPt x))).re := fun x hx => by
    obtain ⟨y, hy⟩ := key x hx
    rw [hy]; rfl
  refine ⟨fun x => (value (φ (realPt x))).re, fun x hx => ?_, e1⟩
  have h1 : ContinuousWithinAt (fun x => φ (realPt x)) {x | d.f (realPt x) ∈ Z} x :=
    (c.cont (realPt x) ⟨real_cl x, hx⟩).comp ((OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousWithinAt)
      fun y hy => ⟨real_cl y, hy⟩
  have h2 : ContinuousAt value (φ (realPt x)) := by
    obtain ⟨y, hy⟩ := key x hx
    rw [hy]; exact N1_1.continuousAt_value _
  exact Complex.continuous_re.continuousAt.comp_continuousWithinAt (ContinuousAt.comp_continuousWithinAt (f := fun x => φ (realPt x)) h2 h1)

/-- The thresholds of the two chords and the change of charts on the line: it is strictly increasing, and it takes the thresholds to one another. -/
theorem line : ∃ ψ : ℝ → ℝ, (∀ x, d.f (realPt x) ∈ Z → φ (realPt x) = realPt (ψ x)) ∧
    (∀ x x', d.f (realPt x) ∈ Z → d.f (realPt x') ∈ Z → x < x' → ψ x < ψ x') ∧ (d.f (realPt 0) ∈ Z → ψ 0 = 0) ∧
    ∀ s, ∀ x ∈ s.ray, d.f (realPt x) ∈ Z → ψ x ∈ s.ray ∧ d.w.cum s |x| = e.w.cum s |ψ x| := by
  obtain ⟨ψ, ψc, hψ⟩ := h.on_line c
  choose t t0 tP tF tz tl th tm using fun s => h.a.shape s
  choose t' t0' tP' tF' tz' tl' th' tm' using fun s => h.b.shape s
  have ss : ∀ s : Side, s.sign * s.sign = 1 := fun s => by cases s <;> norm_num [Side.sign]
  have sg : ∀ (s : Side) (x : ℝ), x = s.sign * (s.sign * x) := fun s x => by rw [← mul_assoc, ss, one_mul]
  have val : ∀ x, d.f (realPt x) ∈ Z → e.f (realPt (ψ x)) = d.f (realPt x) := fun x hx => by
    rw [← hψ x hx]; exact c.eq _ (real_cl x) hx
  have inj : ∀ x x', d.f (realPt x) ∈ Z → d.f (realPt x') ∈ Z → ψ x = ψ x' → x = x' := fun x x' hx hx' he => by
    obtain ⟨φ', c'⟩ := h.symm.exists_chg
    have h1 := c.back c' h.a.good h.op (real_cl x) hx
    have h2 := c.back c' h.a.good h.op (real_cl x') hx'
    rw [hψ x hx, he, ← hψ x' hx', h2] at h1
    exact (Complex.ofReal_injective (OnePoint.coe_injective h1)).symm
  -- times on matching flanks
  -- beyond the threshold
  have out : ∀ s m, t s < m → d.f (realPt (s.sign * m)) ∈ Z → t' s < s.sign * ψ (s.sign * m) := fun s m hm hZ => by
    obtain ⟨nP, r, hr, er⟩ := tF s m hm
    have v := val _ hZ
    obtain ⟨σ, hσ⟩ := h.same s
    have er' : (F s).rep ⟨r, hr⟩ = d.f (realPt (s.sign * m)) := (N17_2Chart.run_coe (F s) ⟨r, hr⟩).symm.trans er
    have mG : d.f (realPt (s.sign * m)) ∈ (G s).trace := by
      rw [← er', hσ ⟨r, hr⟩ (Or.inl (by rw [er']; exact hZ))]; exact N17_2Chart.rep_mem_trace _ _
    -- the side of the image
    have key : ∀ s' : Side, 0 ≤ s'.sign * ψ (s.sign * m) → t' s < s.sign * ψ (s.sign * m) := fun s' h0 => by
      have h1 : t' s' < s'.sign * ψ (s.sign * m) := not_le.1 fun h2 => nP (by
        have := tP' s' _ h0 h2
        rwa [← sg, v] at this)
      by_cases hs : s' = s
      · rwa [hs] at h1
      · have h2 := (tF' s' _ h1).2
        rw [← sg, v] at h2
        rcases h.b.meet s' s hs _ h2 mG with h3 | h3
        · exact absurd (h3 ▸ h.a.zero_mem) nP
        · exact absurd h3 (h.a.not_pole _)
    rcases le_total 0 (ψ (s.sign * m)) with h0 | h0
    · exact key .right (by norm_num [Side.sign]; exact h0)
    · exact key .left (by norm_num [Side.sign]; exact h0)
  -- the order on one flank
  have flank : ∀ s m m', t s < m → m < m' → d.f (realPt (s.sign * m)) ∈ Z → d.f (realPt (s.sign * m')) ∈ Z →
      s.sign * ψ (s.sign * m) < s.sign * ψ (s.sign * m') := fun s m m' hm hmm hZ hZ' => by
    obtain ⟨r, hr, er⟩ := (tF s m hm).2
    obtain ⟨r', hr', er'⟩ := (tF s m' (hm.trans hmm)).2
    have lt := tm s r hr r' hr' m m' hm.le hmm er.symm er'.symm
    obtain ⟨σ, hσ⟩ := h.same s
    have w : ∀ {r m} (hr : r ∈ Icc (0 : ℝ) 1), (F s).run r = d.f (realPt (s.sign * m)) → d.f (realPt (s.sign * m)) ∈ Z →
        e.f (realPt (s.sign * (s.sign * ψ (s.sign * m)))) = (G s).run (σ ⟨r, hr⟩ : ℝ) := fun {r m} hr er hZ => by
      have e1 : (F s).rep ⟨r, hr⟩ = d.f (realPt (s.sign * m)) := (N17_2Chart.run_coe (F s) ⟨r, hr⟩).symm.trans er
      rw [← sg, val _ hZ, N17_2Chart.run_coe, ← hσ _ (Or.inl (by rw [e1]; exact hZ)), e1]
    have lt' : (σ ⟨r, hr⟩ : ℝ) < σ ⟨r', hr'⟩ := σ.strictMono (show (⟨r, hr⟩ : unitInterval) < ⟨r', hr'⟩ from lt)
    rcases lt_trichotomy (s.sign * ψ (s.sign * m)) (s.sign * ψ (s.sign * m')) with h1 | h1 | h1
    · exact h1
    · have h2 : ψ (s.sign * m) = ψ (s.sign * m') := by rw [sg s (ψ (s.sign * m)), h1, ← sg]
      have h3 := inj _ _ hZ hZ' h2
      have h4 : m = m' := by rw [sg s m, h3, ← sg]
      exact absurd h4 hmm.ne
    · exact absurd (tm' s _ (σ ⟨r', hr'⟩).2 _ (σ ⟨r, hr⟩).2 _ _ (out s m' (hm.trans hmm) hZ').le h1 (w hr' er' hZ') (w hr er hZ))
        (not_lt.2 lt'.le)
  have R1 : Side.right.sign = 1 := rfl
  have L1 : Side.left.sign = -1 := rfl
  have zz : d.f (realPt 0) ∈ Z → ψ 0 = 0 := fun hZ => by
    have h1 := h.b.uniq_tip (real_cl (ψ 0)) (by rw [val 0 hZ, ← zero_real]; exact h.a.launch)
    rw [zero_real] at h1
    exact Complex.ofReal_injective (OnePoint.coe_injective h1)
  -- the path
  have mid : P ⊆ Z → StrictMonoOn ψ (Icc (-t .left) (t .right)) ∧ ψ (t .right) = t' .right ∧ ψ (-t .left) = -t' .left := fun hPZ => by
    have iP : ∀ x ∈ Icc (-t .left) (t .right), d.f (realPt x) ∈ P := fun x hx => by
      rcases le_total 0 x with h0 | h0
      · have := tP .right x h0 hx.2
        rwa [R1, one_mul] at this
      · have := tP .left (-x) (neg_nonneg.2 h0) (neg_le.1 hx.1)
        rwa [L1, neg_one_mul, neg_neg] at this
    have oP : ∀ s x, d.f (realPt x) ∈ P → s.sign * ψ x ≤ t' s := fun s x hx => not_lt.1 fun h1 => by
      have := (tF' s _ h1).1
      rw [← sg, val x (hPZ hx)] at this
      exact this hx
    have cc : ContinuousOn ψ (Icc (-t .left) (t .right)) := ψc.mono fun x hx => hPZ (iP x hx)
    -- the thresholds
    have ends : ∀ s, s.sign * ψ (s.sign * t s) = t' s := fun s => by
      have hz : d.f (realPt (s.sign * t s)) ∈ P := by rw [tz s]; exact h.a.zero_mem
      refine le_antisymm (oP s _ hz) ?_
      have h1 : ContinuousWithinAt ψ {x | d.f (realPt x) ∈ Z} (s.sign * t s) := ψc _ (hPZ hz)
      have op : IsOpen {m : ℝ | d.f (realPt (s.sign * m)) ∈ Z} := h.op.preimage (h.a.contg s)
      have ev : ∀ᶠ m in 𝓝[>] t s, d.f (realPt (s.sign * m)) ∈ Z := nhdsWithin_le_nhds (op.mem_nhds (hPZ hz))
      have h2 : Tendsto (fun m => s.sign * m) (𝓝[>] t s) (𝓝[{x | d.f (realPt x) ∈ Z}] (s.sign * t s)) :=
        tendsto_nhdsWithin_iff.2 ⟨((continuous_const.mul continuous_id).tendsto (t s)).mono_left nhdsWithin_le_nhds, ev⟩
      refine ge_of_tendsto ((h1.tendsto.comp h2).const_mul s.sign) ?_
      filter_upwards [ev, self_mem_nhdsWithin] with m h3 h4 using (out s m h4 h3).le
    have eR := ends .right
    have eL := ends .left
    rw [R1, one_mul, one_mul] at eR
    rw [L1, neg_one_mul, neg_one_mul] at eL
    have eL' : ψ (-t .left) = -t' .left := by rw [← eL, neg_neg]
    refine ⟨cc.strictMonoOn_of_injOn_Icc (by linarith [t0 .left, t0 .right]) (by rw [eR, eL']; linarith [t0' .left, t0' .right])
      fun x hx y hy hxy => inj x y (hPZ (iP x hx)) (hPZ (iP y hy)) hxy, eR, eL'⟩
  -- where a point over `Z` can be
  have inside : ∀ x, d.f (realPt x) ∈ Z → x ∈ Icc (-t .left) (t .right) → P ⊆ Z := fun x hx hI => by
    refine h.side.resolve_right fun hdis => disjoint_left.1 hdis ?_ hx
    rcases le_total 0 x with h0 | h0
    · have := tP .right x h0 hI.2
      rwa [R1, one_mul] at this
    · have := tP .left (-x) (neg_nonneg.2 h0) (neg_le.1 hI.1)
      rwa [L1, neg_one_mul, neg_neg] at this
  have outR : ∀ x, d.f (realPt x) ∈ Z → t .right < x → t' .right < ψ x := fun x hx h1 => by
    have := out .right x h1 (by rwa [R1, one_mul])
    rwa [R1, one_mul, one_mul] at this
  have outL : ∀ x, d.f (realPt x) ∈ Z → x < -t .left → ψ x < -t' .left := fun x hx h1 => by
    have := out .left (-x) (by linarith) (by rwa [L1, neg_one_mul, neg_neg])
    rw [L1, neg_one_mul, neg_one_mul, neg_neg] at this
    linarith
  have tL := t0 .left; have tR := t0 .right; have tL' := t0' .left; have tR' := t0' .right
  have mono : ∀ x x', d.f (realPt x) ∈ Z → d.f (realPt x') ∈ Z → x < x' → ψ x < ψ x' := fun x x' hx hx' hxx => by
    by_cases a1 : x < -t .left
    · have b1 := outL x hx a1
      by_cases a2 : x' < -t .left
      · have := flank .left (-x') (-x) (by linarith) (by linarith) (by rwa [L1, neg_one_mul, neg_neg]) (by rwa [L1, neg_one_mul, neg_neg])
        rw [L1, neg_one_mul, neg_one_mul, neg_neg, neg_one_mul, neg_one_mul, neg_neg] at this
        linarith
      · by_cases a3 : t .right < x'
        · linarith [outR x' hx' a3]
        · obtain ⟨m1, -, m3⟩ := mid (inside x' hx' ⟨not_lt.1 a2, not_lt.1 a3⟩)
          have := m1.monotoneOn ⟨le_rfl, by linarith⟩ ⟨not_lt.1 a2, not_lt.1 a3⟩ (not_lt.1 a2)
          linarith
    · by_cases a3 : t .right < x'
      · have b1 := outR x' hx' a3
        by_cases a4 : t .right < x
        · have := flank .right x x' a4 hxx (by rwa [R1, one_mul]) (by rwa [R1, one_mul])
          rwa [R1, one_mul, one_mul, one_mul, one_mul] at this
        · obtain ⟨m1, m2, -⟩ := mid (inside x hx ⟨not_lt.1 a1, not_lt.1 a4⟩)
          have := m1.monotoneOn ⟨not_lt.1 a1, not_lt.1 a4⟩ ⟨by linarith, le_rfl⟩ (not_lt.1 a4)
          linarith
      · have h1 : x ∈ Icc (-t .left) (t .right) := ⟨not_lt.1 a1, hxx.le.trans (not_lt.1 a3)⟩
        exact (mid (inside x hx h1)).1 h1 ⟨(not_lt.1 a1).trans hxx.le, not_lt.1 a3⟩ hxx
  refine ⟨ψ, hψ, mono, zz, fun s x hx hZ => ?_⟩
  have hs1 : |s.sign| = 1 := by cases s <;> norm_num [Side.sign]
  have ax : ∀ {y : ℝ}, 0 < s.sign * y → |y| = s.sign * y := fun {y} hy => by
    rw [← abs_of_pos hy, abs_mul, hs1, one_mul]
  have hx' : 0 < s.sign * x := hx
  by_cases h1 : t s < s.sign * x
  · have h2 := out s _ h1 (by rwa [← sg])
    rw [← sg] at h2
    have h3 : 0 < s.sign * ψ x := (t0' s).trans h2
    exact ⟨h3, by rw [ax hx', ax h3, th s _ h1.le, th' s _ h2.le]⟩
  · have hI : x ∈ Icc (-t .left) (t .right) := by
      cases s
      · rw [L1, neg_one_mul] at h1 hx'; constructor <;> linarith
      · rw [R1, one_mul] at h1 hx'; constructor <;> linarith
    have hPZ := inside x hZ hI
    obtain ⟨m1, m2, m3⟩ := mid hPZ
    have h0 : d.f (realPt 0) ∈ Z := hPZ (by rw [← zero_real, show d.f (pt 0) = tip from h.a.launch]; exact h.a.tipP)
    have i0 : (0 : ℝ) ∈ Icc (-t .left) (t .right) := ⟨by linarith, by linarith⟩
    have z0 := zz h0
    have h3 : 0 < s.sign * ψ x := by
      cases s
      · rw [L1, neg_one_mul] at hx' ⊢; have := m1 hI i0 (by linarith); linarith
      · rw [R1, one_mul] at hx' ⊢; have := m1 i0 hI hx'; linarith
    refine ⟨h3, ?_⟩
    rw [ax hx', ax h3]
    rcases (not_lt.1 h1).eq_or_lt with h4 | h4
    · have h5 : s.sign * ψ x = t' s := by
        cases s
        · rw [L1, neg_one_mul] at h4 ⊢
          rw [show x = -t .left by linarith, m3, neg_neg]
        · rw [R1, one_mul] at h4 ⊢
          rw [h4, m2]
      rw [h4, h5, th s _ le_rfl, th' s _ le_rfl]
    · have h5 : s.sign * ψ x < t' s := by
        cases s
        · rw [L1, neg_one_mul] at h4 ⊢
          have := m1 ⟨le_rfl, by linarith⟩ hI (show -t .left < x by linarith); linarith
        · rw [R1, one_mul] at h4 ⊢
          have := m1 hI ⟨by linarith, le_rfl⟩ h4; linarith
      rw [tl s _ hx' h4, tl' s _ h3 h5]

omit c in
theorem one_way {u : Sph} (hu : u ∈ closure half \ half) (hZ : d.f u ∈ Z) : d.matchesAt e u := by
  obtain ⟨φ, c⟩ := h.exists_chg
  obtain ⟨ψ, hψ, -, zz, sd⟩ := h.line c
  refine ⟨φ u, ⟨c.cl u hu.1 hZ, h.bdry c hu.1 hu.2 hZ⟩, (c.eq u hu.1 hZ).symm, ?_, (c.lim h.a.good h.op hu.1 hZ).2.2⟩
  rcases N11_4F.boundary_cases hu.1 hu.2 with rfl | rfl | ⟨s, y, hy, rfl⟩
  · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
    rw [zero_real] at hZ ⊢
    rw [hψ 0 hZ, zz hZ]
  · exact Or.inl ⟨rfl, h.b.uniq_pole (c.cl _ hu.1 hZ) ((c.eq _ hu.1 hZ).trans h.a.goal)⟩
  · obtain ⟨h1, h2⟩ := sd s y hy hZ
    exact Or.inr (Or.inr ⟨s, y, hy, ψ y, h1, rfl, hψ y hZ, h2⟩)

omit c in
/-- **The two chords agree in the window.** -/
theorem agrees : d.agrees e Z := ⟨h.reg, fun _ hu hZ => h.one_way hu hZ, fun _ hu hZ => h.symm.one_way hu hZ⟩

omit c in
/-- **The accesses in the window come in the same order.** -/
theorem order : InOrder d e Z := by
  obtain ⟨φ, c⟩ := h.exists_chg
  obtain ⟨ψ, hψ, mono, -, -⟩ := h.line c
  set T := localCoord (InverseOn e.f half ∘ d.f) with hT
  intro O _ hO x x' y y' hx hx' nx nx' tx tx' hxx
  have key : ∀ x y : ℝ, d.f (realPt x) ∈ Z → (𝓝[O] (x : ℂ)).NeBot → Tendsto T (𝓝[O] (x : ℂ)) (𝓝 (y : ℂ)) → y = ψ x := fun x y hx nx tx => by
    have h1 := (c.lim h.a.good h.op (real_cl x) hx).2.2
    rw [hψ x hx] at h1
    have h2 : Tendsto pt (𝓝[O] (x : ℂ)) (𝓝[half] (realPt x)) := tendsto_nhdsWithin_iff.2
      ⟨(OnePoint.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun z hz => ⟨z, (hO hz).1, rfl⟩⟩
    have h3 : Tendsto T (𝓝[O] (x : ℂ)) (𝓝 (value (realPt (ψ x)))) :=
      (show Tendsto value (𝓝 (realPt (ψ x))) (𝓝 (value (realPt (ψ x)))) from N1_1.continuousAt_value _).comp (h1.comp h2)
    exact Complex.ofReal_injective (tendsto_nhds_unique tx h3)
  rw [key x y hx nx tx, key x' y' hx' nx' tx']
  exact mono x x' hx hx' hxx

end Pairing

end IGBlueprint.Lib.N11_4Rtw
