import IGBlueprint.Lib.N47_2FinEdg

/-!
# Node 47.2: a band given with its set of disks

`Pre Z G X`: the clauses of `Z.ordered X` without the three closing ones, for a given set `G` of fitted chambers in place of `Z.disks`.

* `disks_eq`: then `G` is the set of all disks. A disk is given by its two edges, and an open edge has no contact.
* `outside_near`: near a boundary point of a Jordan domain there are points outside of its closure.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N47_2Fin

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

variable {f : SphereMap} {U : Region} {x y z w : Sph} {X : Curve} {s : Side} {Z : BankPair} {G : Set Chamber} {C : Chamber}

/-- The band with the given set of disks. -/
structure Pre (Z : BankPair) (G : Set Chamber) (X : Curve) : Prop where
  walk : ∀ s, (Z s).Simple ∧ (Z s).start = X.finish ∧ (Z s).finish = X.start
  order : ∀ x ∈ Z.contacts, ∀ y ∈ Z.contacts, (Z .left).precedes x y ↔ (Z .right).precedes x y
  thin : ∀ c : Curve, c.Simple → ¬ c.trace ⊆ Z.contacts
  edge : ∀ s, ∀ z ∈ (Z s).trace \ Z.contacts, ∃! C ∈ G, z ∈ (Z.across C s).openTrace
  apart : ∀ C ∈ G, ∀ B ∈ G, C ≠ B → Disjoint C.U B.U
  tiled : Tiled X G
  back : ∀ s, BackwardsOn X (Z s)
  prior : ∀ C ∈ G, ∀ B ∈ G, C ≠ B → (C.prior B X ↔ (Z .left).precedes B.enter C.leave)
  once : ∀ z ∈ Z.contacts, X.visits z = 1
  inside : ∀ z ∈ X.trace \ Z.contacts, ∃! C ∈ G, z ∈ closure C.U ∧ X.times z ⊆ C.interval X
  fit : G ⊆ Z.disks

theorem pre_of_ordered (h : Z.ordered X) : Pre Z Z.disks X :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.1, Subset.rfl⟩

theorem contact_on (s : Side) (hw : w ∈ Z.contacts) : w ∈ (Z s).trace := by
  cases s; exacts [hw.1, hw.2]

theorem contact_of {s s' : Side} (h : w ∈ (Z s).trace) (h' : w ∈ (Z s').trace) (hs : s ≠ s') : w ∈ Z.contacts := by
  cases s <;> cases s' <;> first | exact absurd rfl hs | exact ⟨h, h'⟩ | exact ⟨h', h⟩

theorem realPt_front (t : ℝ) : realPt t ∈ frontier half := by
  rw [N1_1.isOpen_half.frontier_eq]; exact ⟨real_cl t, N7_3Fin.realPt_not_half t⟩

theorem exch_real {t : ℝ} (ht : t ≠ 0) : exchange (realPt t) = realPt (-t⁻¹) := by
  have h : exchange (pt (t : ℂ)) = pt (-(t : ℂ)⁻¹) := N59_2Fin.exchange_of_ne (by exact_mod_cast ht)
  exact h.trans (congrArg pt (by push_cast; rfl))

/-- The frontier of a disk. -/
theorem front_cases (hC : C ∈ Z.disks) (hv : w ∈ frontier C.U) :
    w = C.leave ∨ w = C.enter ∨ ∃ s, w ∈ (Z.across C s).openTrace := by
  obtain ⟨-, -, -, k, hk, hkb⟩ := hC
  rw [(N38_1Fin.frontier_strip hk).1] at hv
  obtain ⟨v, hv, rfl⟩ := hv
  rcases N17_2Far.frontier_half_cases hv with rfl | ⟨t, rfl⟩
  · exact Or.inr (Or.inl hk.1.2.2)
  · by_cases ht : t = 0
    · subst ht; left
      show k (realPt 0) = _
      rw [N7_3Fin.realPt_zero, hk.1.2.1]
    · obtain ⟨s, h⟩ := N9_3Fin.sign_pos_or ht
      exact Or.inr (Or.inr ⟨s, hkb s ▸ ⟨_, ⟨t, h, rfl⟩, rfl⟩⟩)

theorem across_open (hC : C ∈ Z.disks) : (Z.across C s).openTrace ⊆ frontier C.U := by
  obtain ⟨-, -, -, k, hk, hkb⟩ := hC
  rw [← hkb s, (N38_1Fin.frontier_strip hk).1]
  refine image_mono ?_
  rintro _ ⟨t, -, rfl⟩
  exact realPt_front t

theorem across_sub (hC : C ∈ Z.disks) : (Z.across C s).trace ⊆ (Z s).trace := N15_8Fin.between_sub (hC.2.2.1 s)

theorem open_sub (c : Curve) : c.openTrace ⊆ c.trace := image_mono Ioo_subset_Icc_self

theorem front_rim (hC : C ∈ Z.disks) : frontier C.U ⊆ Z.rim := fun w hw => by
  rcases front_cases hC hw with rfl | rfl | ⟨s, h⟩
  · exact Or.inl hC.2.1.1
  · exact Or.inl hC.1.1
  · have h1 := across_sub hC (open_sub _ h)
    cases s; exacts [Or.inl h1, Or.inr h1]

theorem disk_ne (hC : C ∈ Z.disks) : C.leave ≠ C.enter := by
  obtain ⟨f, hf, -⟩ := hC.2.2.2; exact strip_ne hf

/-- The edge of a disk in the clock of the walk. -/
theorem edge_times (hs : (Z s).Simple) (hC : C ∈ Z.disks) : ∃ l ∈ I, ∃ e ∈ I, l < e ∧ (Z s).run l = C.leave ∧ (Z s).run e = C.enter ∧
    (Z.across C s).openTrace = (Z s).run '' Ioo l e := by
  obtain ⟨l, hl, e, he, hle, e1, e2⟩ := N15_8Fin.order_times hs (hC.2.2.1 s) (disk_ne hC)
  refine ⟨l, hl, e, he, hle, e1, e2, ?_⟩
  show ((Z s).between C.leave C.enter).openTrace = _
  rw [← e1, ← e2]; exact (N15_8Fin.run_arc hs hl he hle).2

/-- **An open edge has no contact.** -/
theorem edge_free (hs : ∀ s, (Z s).Simple) (ho : ∀ x ∈ Z.contacts, ∀ y ∈ Z.contacts, (Z .left).precedes x y ↔ (Z .right).precedes x y)
    (hC : C ∈ Z.disks) (hw : w ∈ (Z.across C s).openTrace) : w ∉ Z.contacts := by
  intro hc
  obtain ⟨l, hl, e, he, hle, e1, e2, e3⟩ := edge_times (hs s) hC
  rw [e3] at hw
  obtain ⟨t, ht, rfl⟩ := hw
  have ht' : t ∈ I := ⟨hl.1.trans ht.1.le, ht.2.le.trans he.2⟩
  have p1 : (Z s).precedes C.leave ((Z s).run t) := by rw [← e1]; exact (prec_iff (hs s) hl ht').2 ht.1.le
  have p2 : (Z s).precedes ((Z s).run t) C.enter := by rw [← e2]; exact (prec_iff (hs s) ht' he).2 ht.2.le
  have both : ∀ {p q}, p ∈ Z.contacts → q ∈ Z.contacts → (Z s).precedes p q → ∀ r, (Z r).precedes p q := fun {p q} hp hq h r => by
    have h1 := ho p hp q hq
    cases s <;> cases r <;> first | exact h | exact h1.1 h | exact h1.2 h
  rcases between_ends hs hC.2.2.2 (both hC.2.1 hc p1) (both hc hC.1 p2) with h | h
  · rw [← e1] at h; exact ht.1.ne' (hs s ht' hl h)
  · rw [← e2] at h; exact ht.2.ne (hs s ht' he h)

/-- Every piece of a walk has a point off the contacts. -/
theorem free_point {c : Curve} (hc : c.Simple) (ht : ∀ c : Curve, c.Simple → ¬ c.trace ⊆ Z.contacts) {l e : ℝ} (hl : l ∈ I) (he : e ∈ I)
    (h : l < e) : ∃ t ∈ Ioo l e, c.run t ∉ Z.contacts := by
  have hh : l < (l + e) / 2 ∧ (l + e) / 2 < e := ⟨by linarith, by linarith⟩
  have h1 : (l + (l + e) / 2) / 2 ∈ I := ⟨by linarith [hl.1, he.1], by linarith [hl.2, he.2]⟩
  have h2 : (l + e) / 2 ∈ I := ⟨by linarith [hl.1, he.1], by linarith [hl.2, he.2]⟩
  have h3 : (l + (l + e) / 2) / 2 < (l + e) / 2 := by linarith
  obtain ⟨p, hp, hp'⟩ := not_subset.1 (ht _ (part_arc hc h1 h2 h3).simple)
  rw [N15_1.trace_part c h1.1 h3.le h2.2] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  exact ⟨t, ⟨by linarith [ht.1], ht.2.trans_lt hh.2⟩, hp'⟩

/-- **Disks with a common point on open edges are equal.** -/
theorem edge_unique (hs : ∀ s, (Z s).Simple)
    (ho : ∀ x ∈ Z.contacts, ∀ y ∈ Z.contacts, (Z .left).precedes x y ↔ (Z .right).precedes x y) {B C : Chamber} (hB : B ∈ Z.disks)
    (hC : C ∈ Z.disks) (hp : w ∈ (Z.across B s).openTrace) (hq : w ∈ (Z.across C s).openTrace) : B = C := by
  have key : B.leave = C.leave ∧ B.enter = C.enter := by
    obtain ⟨l, hl, e, he, hle, e1, e2, e3⟩ := edge_times (hs s) hB
    obtain ⟨l', hl', e', he', hle', e1', e2', e3'⟩ := edge_times (hs s) hC
    have fB : ∀ t ∈ Ioo l e, (Z s).run t ∉ Z.contacts := fun t ht => edge_free hs ho hB (e3 ▸ mem_image_of_mem _ ht)
    have fC : ∀ t ∈ Ioo l' e', (Z s).run t ∉ Z.contacts := fun t ht => edge_free hs ho hC (e3' ▸ mem_image_of_mem _ ht)
    rw [e3] at hp
    rw [e3'] at hq
    obtain ⟨t, ht, rfl⟩ := hp
    obtain ⟨t', ht', h1⟩ := hq
    have : t' = t := hs s ⟨hl'.1.trans ht'.1.le, ht'.2.le.trans he'.2⟩ ⟨hl.1.trans ht.1.le, ht.2.le.trans he.2⟩ h1
    subst this
    have hll : l = l' := by
      rcases lt_trichotomy l l' with h2 | h2 | h2
      · exact absurd (by rw [e1']; exact hC.2.1) (fB l' ⟨h2, ht'.1.trans ht.2⟩)
      · exact h2
      · exact absurd (by rw [e1]; exact hB.2.1) (fC l ⟨h2, ht.1.trans ht'.2⟩)
    have hee : e = e' := by
      rcases lt_trichotomy e e' with h2 | h2 | h2
      · exact absurd (by rw [e2]; exact hB.1) (fC e ⟨ht'.1.trans ht.2, h2⟩)
      · exact h2
      · exact absurd (by rw [e2']; exact hC.1) (fB e' ⟨ht.1.trans ht'.2, h2⟩)
    exact ⟨by rw [← e1, ← e1', hll], by rw [← e2, ← e2', hee]⟩
  obtain ⟨a1, a2⟩ := key
  obtain ⟨f, hf, hfb⟩ := hB.2.2.2
  obtain ⟨g, hg, hgb⟩ := hC.2.2.2
  have hU : B.U = C.U := by
    refine region_eq hf (a1 ▸ a2 ▸ hg) fun s => ?_
    rw [hfb s, hgb s]; unfold BankPair.across; rw [a1, a2]
  cases B; cases C; simp only at a1 a2 hU; subst a1; subst a2; subst hU; rfl

/-- **The given set is the set of all disks.** -/
theorem disks_eq (h : Pre Z G X) : Z.disks = G := by
  refine Subset.antisymm (fun D hD => ?_) h.fit
  have hs := fun s => (h.walk s).1
  obtain ⟨l, hl, e, he, hle, e1, e2, e3⟩ := edge_times (hs .left) hD
  obtain ⟨t, ht, hn⟩ := free_point (hs .left) h.thin hl he hle
  have hp : (Z .left).run t ∈ (Z.across D .left).openTrace := e3 ▸ mem_image_of_mem _ ht
  obtain ⟨C, ⟨hC, hq⟩, -⟩ := h.edge .left _ ⟨across_sub hD (open_sub _ hp), hn⟩
  exact edge_unique hs h.order hD (h.fit hC) hp hq ▸ hC

/-- **Near the boundary of a Jordan domain there are points outside.** -/
theorem outside_near (hf : StripChart f U x y) (hU : closure U ≠ univ) (t₀ : ℝ) : f (realPt t₀) ∈ closure (closure U)ᶜ := by
  rw [closure_compl]
  intro hin
  have hfs := N38_1Fin.frontier_strip hf
  have hc : Continuous fun t : ℝ => f (realPt t) :=
    hf.1.1.2.comp_continuous N14_1.isEmbedding_realPt.continuous real_cl
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_interior.preimage hc) t₀ hin
  have hE := N17_2Rev.continuous_exchange
  have hT : Continuous (translate (t₀ : ℂ)) := N5_2.continuous_translate _
  let m : ℝ → Sph := fun u => translate (t₀ : ℂ) (exchange (realPt ((2 * u - 1) * (2 / δ))))
  have hm : ∀ u, m u ∈ closure half := fun u =>
    N5_2L.translate_closure (by simp) (N17_2Raw.mapsTo_exchange (real_cl _))
  have hmc : Continuous m := hT.comp (hE.comp (N14_1.isEmbedding_realPt.continuous.comp (by fun_prop)))
  have hmi : Function.Injective m := fun u v h => by
    have h1 := N7_1C.exchange_injective (N5_2L.translate_injective _ h)
    have h2 : (2 * u - 1) * (2 / δ) = (2 * v - 1) * (2 / δ) := by exact_mod_cast OnePoint.coe_injective h1
    have h3 := mul_right_cancel₀ (by positivity) h2
    linarith
  have hγ : Continuous (f ∘ m) := hf.1.1.2.comp_continuous hmc hm
  have hinj : InjOn (f ∘ m) I := fun u _ v _ h => hmi (hf.2 (hm u) (hm v) h)
  obtain ⟨φ, hφ⟩ := N43_4Fin.exists_clock_inj hγ.continuousOn hinj
  set A := Curve.ofFun (f ∘ m) with hA
  have htr : A.trace = (f ∘ m) '' I := N5_2.trace_ofFun hγ.continuousOn
  have hconn := (N74_1Full.isConnected_compl_trace (hφ.simple hinj)).isPreconnected
  have hsub : A.trace ⊆ closure U := by
    rw [htr, hfs.2.1]; rintro _ ⟨u, -, rfl⟩; exact ⟨_, hm u, rfl⟩
  -- the small piece is not on the arc
  have hsmall : ∀ t : ℝ, |t - t₀| < δ / 2 → f (realPt t) ∉ A.trace := by
    intro t ht h
    rw [htr] at h
    obtain ⟨u, hu, h1⟩ := h
    have h2 : m u = realPt t := hf.2 (hm u) (real_cl t) h1
    have h3 : exchange (realPt ((2 * u - 1) * (2 / δ))) = realPt (t - t₀) := by
      refine N5_2L.translate_injective (t₀ : ℂ) ?_
      rw [show translate (t₀ : ℂ) (exchange (realPt ((2 * u - 1) * (2 / δ)))) = m u from rfl, h2]
      exact congrArg pt (by push_cast; ring)
    by_cases h0 : (2 * u - 1) * (2 / δ) = 0
    · rw [h0, N7_3Fin.realPt_zero, N59_2Fin.exchange_zero] at h3
      exact OnePoint.coe_ne_infty _ h3.symm
    · rw [exch_real h0] at h3
      have h4 : -((2 * u - 1) * (2 / δ))⁻¹ = t - t₀ := by exact_mod_cast OnePoint.coe_injective h3
      rw [← h4, abs_neg, abs_inv, abs_mul, abs_of_pos (by positivity : 0 < 2 / δ)] at ht
      have h5 : |2 * u - 1| ≤ 1 := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have h6 : 0 < |2 * u - 1| := abs_pos.2 fun h => h0 (by rw [h, zero_mul])
      have h7 : δ / 2 ≤ (|2 * u - 1| * (2 / δ))⁻¹ := by
        rw [le_inv_comm₀ (by positivity) (by positivity)]
        calc |2 * u - 1| * (2 / δ) ≤ 1 * (2 / δ) := by gcongr
          _ = (δ / 2)⁻¹ := by rw [one_mul, inv_div]
      linarith
  have hlarge : ∀ t : ℝ, δ / 2 ≤ |t - t₀| → f (realPt t) ∈ A.trace := by
    intro t ht
    have h0 : t - t₀ ≠ 0 := fun h => by rw [h, abs_zero] at ht; linarith
    rw [htr]
    refine ⟨(1 - (t - t₀)⁻¹ * (δ / 2)) / 2, ?_, congrArg f ?_⟩
    · have h1 : |(t - t₀)⁻¹ * (δ / 2)| ≤ 1 := by
        rw [abs_mul, abs_inv, abs_of_pos (by positivity : 0 < δ / 2), inv_mul_le_iff₀ (abs_pos.2 h0), mul_one]; exact ht
      have h2 := abs_le.1 h1
      exact ⟨by linarith [h2.2], by linarith [h2.1]⟩
    · have e1 : (2 * ((1 - (t - t₀)⁻¹ * (δ / 2)) / 2) - 1) * (2 / δ) = -(t - t₀)⁻¹ := by field_simp; ring
      show translate _ (exchange (realPt ((2 * ((1 - (t - t₀)⁻¹ * (δ / 2)) / 2) - 1) * (2 / δ)))) = _
      rw [e1, exch_real (neg_ne_zero.2 (inv_ne_zero h0)), inv_neg, inv_inv, neg_neg]
      exact congrArg pt (by push_cast; ring)
  have hpole : f pole ∈ A.trace := by
    rw [htr]
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, congrArg f ?_⟩
    show translate _ (exchange (realPt ((2 * (1 / 2) - 1) * (2 / δ)))) = _
    rw [show ((2 : ℝ) * (1 / 2) - 1) * (2 / δ) = 0 by ring, N7_3Fin.realPt_zero, N59_2Fin.exchange_zero]; rfl
  have hoff : closure U \ A.trace ⊆ interior (closure U) := by
    rintro v ⟨hv, hvA⟩
    rw [hfs.2.1] at hv
    obtain ⟨q, hq, rfl⟩ := hv
    rcases N5_2Fin.closure_half_cases' hq with h | rfl | ⟨t, rfl⟩
    · exact interior_maximal subset_closure hf.1.1.1.2.1.1 (hf.1.1.1.2.2.1.mapsTo h)
    · exact absurd hpole hvA
    · have h1 : |t - t₀| < δ / 2 := not_le.1 fun h => hvA (hlarge t h)
      exact hball (show t ∈ ball t₀ δ by rw [mem_ball, Real.dist_eq]; linarith)
  have hall : A.traceᶜ ⊆ interior (closure U) := by
    refine hconn.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl
      (disjoint_left.2 fun v h1 h2 => h2 (interior_subset h1)) (fun v hv => ?_)
      ⟨f (realPt t₀), hsmall t₀ (by rw [sub_self, abs_zero]; positivity), hin⟩
    by_cases h : v ∈ closure U
    · exact Or.inl (hoff ⟨h, hv⟩)
    · exact Or.inr h
  refine hU (eq_univ_of_forall fun v => ?_)
  by_cases h : v ∈ A.trace
  · exact hsub h
  · exact interior_subset (hall h)

end IGBlueprint.Lib.N47_2Fin
