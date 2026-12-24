import IGBlueprint.Lib.N78_MykCel
import IGBlueprint.Lib.N78_MuaPkt

/-!
# Node 78.1, `CoverStep`: the line pressed onto the bank

`Press E e K s₁ L`: the line `L` follows the bank from the beginning of `E` to the last contact of `E` with the heights `K`, and `E` afterwards.
`exists_press`: it exists. `Press.region`: a region between `L` and `E` is bounded by one piece of the bank and one piece of `E`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.Lib.N78_Myk

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N79_1RulHld (Arm dev Dev dev_left dev_right dev_mid mid_uIcc eq_im)
open IGBlueprint.Lib.N79_1Cross (ext)

variable {E : Curve} {e M Y s₁ : ℝ} {K : Set ℝ} {L : ℝ → ℂ}

structure Press (E : Curve) (e : ℝ) (K : Set ℝ) (s₁ : ℝ) (L : ℝ → ℂ) : Prop where
  proper : ProperLine L
  ran : ∀ z ∈ range L, (∃ y ∈ K, z = (y : ℂ) * Complex.I) ∨ ∃ s, (s ≤ 0 ∨ s₁ ≤ s) ∧ ext E s = z
  top : ∀ s, (ext E s).re = 0 → (ext E s).im ∈ K → s ≤ s₁
  alt : L = ext E ∨ (∀ t, t ≤ 0 ∨ 1 ≤ t → L t ∈ range (ext E)) ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∃ y ∈ K, L t = (y : ℂ) * Complex.I

theorem on_unit (P : Arm E e M Y) {s : ℝ} (h : (ext E s).re = 0) : s ∈ Ico (0 : ℝ) 1 := by
  constructor
  · by_contra h1
    rw [P.ext_left (not_le.1 h1).le] at h; simp at h; linarith
  · by_contra h1
    rw [P.ext_right (not_lt.1 h1)] at h; simp at h; linarith [P.wide]

theorem exists_press (P : Arm E e M Y) (hK : IsCompact K) (ho : OrdConnected K) (he : e ∈ K) : ∃ s₁ L, Press E e K s₁ L := by
  have hc := P.proper.cont
  have e0 : ext E 0 = (e : ℂ) * Complex.I := by rw [P.ext_left le_rfl]; simp
  have hcl : IsClosed {s : ℝ | (ext E s).re = 0 ∧ (ext E s).im ∈ K} :=
    (isClosed_eq (Complex.continuous_re.comp hc) continuous_const).inter (hK.isClosed.preimage (Complex.continuous_im.comp hc))
  have hcp : IsCompact {s : ℝ | (ext E s).re = 0 ∧ (ext E s).im ∈ K} :=
    isCompact_Icc.of_isClosed_subset hcl fun s hs => ⟨(on_unit P hs.1).1, (on_unit P hs.1).2.le⟩
  obtain ⟨s₁, ⟨h1, h2⟩, h3⟩ := hcp.exists_isGreatest ⟨0, by rw [e0]; simp, by rw [e0]; simpa using he⟩
  have top : ∀ s, (ext E s).re = 0 → (ext E s).im ∈ K → s ≤ s₁ := fun s q1 q2 => h3 ⟨q1, q2⟩
  have hI := on_unit P h1
  by_cases hne : (ext E s₁).im = e
  · have : s₁ = 0 := P.proper.inj (e0 ▸ Complex.ext (by simp [h1]) (by simp [hne]))
    subst this
    refine ⟨0, ext E, P.proper, ?_, top, Or.inl rfl⟩
    rintro _ ⟨t, rfl⟩; exact Or.inr ⟨t, le_total t 0, rfl⟩
  · have D : Dev (ext E) e s₁ e := ⟨P.proper, fun t ht => P.ext_left ht, fun t ht => P.re_nonneg ht, hI.1, h1, hne,
      fun s hs q1 q2 => absurd (top s q1 (ho.uIcc_subset h2 he q2)) (not_le.2 hs)⟩
    refine ⟨s₁, dev (ext E) s₁ e, D.dev_proper, ?_, top, Or.inr ⟨?_, ?_⟩⟩
    · intro z hz
      rcases D.range_iff.1 hz with ⟨q1, q2⟩ | ⟨q1, q2⟩ | ⟨s, q1, q2⟩
      · refine Or.inr ⟨z.re, Or.inl q1, ?_⟩
        rw [P.ext_left q1]; apply Complex.ext <;> simp [q2]
      · exact Or.inl ⟨z.im, ho.uIcc_subset h2 he q2, eq_im q1⟩
      · exact Or.inr ⟨s, Or.inr q1, q2⟩
    · rintro t (ht | ht)
      · exact ⟨t, by rw [P.ext_left ht, dev_left ht]⟩
      · exact ⟨_, (dev_right D.re0 ht).symm⟩
    · intro t ht
      rw [dev_mid ht.1 ht.2]
      exact ⟨_, ho.uIcc_subset h2 he (mid_uIcc ht.1 ht.2), rfl⟩

/-- A region bounded by a piece of the bank and a piece of the line. -/
structure Bay (E : Curve) (K : Set ℝ) (F G : ℝ → ℂ) (a b c d : ℝ) (L : ℝ → ℂ) (p q p' q' : ℝ) : Prop where
  ends : Ends F G a b c d
  bank : ∀ t ∈ Icc p q, ∃ y ∈ K, L t = (y : ℂ) * Complex.I
  free : ∀ t ∈ Ioo p q, L t ∉ range (ext E)
  fst : ext E p' = L p
  snd : ext E q' = L q
  lt : p' < q'

/-- The times of a cell in which one line meets the other for all times off `(0,1)`. -/
theorem times {F : ℝ → ℂ} {a b : ℝ} (hab : a < b) (h0 : 0 ≤ a) (h1 : b ≤ 1) {R : Set ℂ}
    (hf : ∀ s ∈ Ioo a b, ∀ t : ℝ, s ∈ Ioo (0 : ℝ) 1 → t = N29_5Fin.lt s → F t ∉ R) (hF : ∀ t, t ≤ 0 ∨ 1 ≤ t → F t ∈ R) :
    a ∈ Ioo (0 : ℝ) 1 ∧ b ∈ Ioo (0 : ℝ) 1 ∧ 0 ≤ N29_5Fin.lt a ∧ N29_5Fin.lt b ≤ 1 := by
  obtain ⟨o, ho, ho'⟩ := N29_5Fin.exists_lt 0
  obtain ⟨u, hu, hu'⟩ := N29_5Fin.exists_lt 1
  have k1 : o ≤ a := by
    by_contra h
    obtain ⟨m, hm1, hm2⟩ := exists_between (lt_min hab (not_le.1 h))
    have hmI : m ∈ Ioo (0 : ℝ) 1 := ⟨h0.trans_lt hm1, (hm2.trans_le (min_le_right _ _)).trans ho.2⟩
    exact hf m ⟨hm1, hm2.trans_le (min_le_left _ _)⟩ _ hmI rfl
      (hF _ (Or.inl (ho' ▸ (lt_strictMono hmI ho (hm2.trans_le (min_le_right _ _))).le)))
  have k2 : b ≤ u := by
    by_contra h
    obtain ⟨m, hm1, hm2⟩ := exists_between (max_lt hab (not_le.1 h))
    have hmI : m ∈ Ioo (0 : ℝ) 1 := ⟨hu.1.trans ((le_max_right _ _).trans_lt hm1), hm2.trans_le h1⟩
    exact hf m ⟨(le_max_left _ _).trans_lt hm1, hm2⟩ _ hmI rfl
      (hF _ (Or.inr (hu' ▸ (lt_strictMono hu hmI ((le_max_right _ _).trans_lt hm1)).le)))
  have ha : a ∈ Ioo (0 : ℝ) 1 := ⟨ho.1.trans_le k1, hab.trans_le h1⟩
  have hb : b ∈ Ioo (0 : ℝ) 1 := ⟨h0.trans_lt hab, k2.trans_lt hu.2⟩
  exact ⟨ha, hb, ho' ▸ lt_strictMono.monotoneOn ho ha k1, hu' ▸ lt_strictMono.monotoneOn hb hu k2⟩

/-- A free time of the upper line. -/
theorem cell_free' {F G : ℝ → ℂ} {a b c d : ℝ} (hF : ProperLine F) (hG : ProperLine G) (hB : Below F G) (C : Cell F G a b c d) :
    ∀ t ∈ Ioo c d, ∀ s ∈ Icc (0 : ℝ) 1, lineArc F s ≠ lineArc G t := by
  intro t ht s hs h
  have htI := C.tIcc ⟨ht.1.le, ht.2.le⟩
  refine C.free s ⟨?_, ?_⟩ t htI h
  · exact (contact_lt_iff hF hG hB C.s0I C.t0I hs htI C.opening h).2 ht.1
  · exact (contact_lt_iff hF hG hB hs htI C.s1I C.t1I h C.closing).2 ht.2

namespace Press
variable (Q : Press E e K s₁ L)
include Q

/-- **The region between the pressed line and an upper line.** -/
theorem bay_low (P : Arm E e M Y) (hB : Below L (ext E)) {z : ℂ} (hz : z ∈ Gap L (ext E)) :
    ∃ a b c d, z ∈ jordanIn (rim L (ext E) a b c d) ∧ Bay E K L (ext E) a b c d L (lt a) (lt b) (lt c) (lt d) := by
  obtain ⟨a, b, c, d, C, hzJ, -⟩ := exists_cell Q.proper P.proper hB hz
  rcases Q.alt with h | ⟨h1, h2⟩
  · rw [h] at hz; exact absurd hz.2 (Set.disjoint_left.1 P.proper.sides'.2.2.1 hz.1)
  obtain ⟨ha, hb, h0, h3⟩ := times (F := L) C.slt C.s0 C.s1 (R := range (ext E)) (by
    rintro s hs _ hsI rfl ⟨u, hu⟩
    obtain ⟨y, hy, rfl⟩ := N29_5Fin.exists_lt u
    exact C.free s hs y ⟨hy.1.le, hy.2.le⟩ (by rw [lineArc_mid hsI, lineArc_mid hy, hu])) h1
  have T := ends_of C ha hb
  exact ⟨a, b, c, d, by rw [(T.plane Q.proper P.proper hB).2]; exact hzJ, T, fun t ht => h2 t ⟨h0.trans ht.1, ht.2.trans h3⟩,
    fun t ht => T.free ht, T.fst.symm, T.snd.symm, T.cd⟩

/-- **The region between a lower line and the pressed line.** -/
theorem bay_high (P : Arm E e M Y) (hB : Below (ext E) L) {z : ℂ} (hz : z ∈ Gap (ext E) L) :
    ∃ a b c d, z ∈ jordanIn (rim (ext E) L a b c d) ∧ Bay E K (ext E) L a b c d L (lt c) (lt d) (lt a) (lt b) := by
  obtain ⟨a, b, c, d, C, hzJ, -⟩ := exists_cell P.proper Q.proper hB hz
  rcases Q.alt with h | ⟨h1, h2⟩
  · rw [h] at hz; exact absurd hz.2 (Set.disjoint_left.1 P.proper.sides'.2.2.1 hz.1)
  have fr := cell_free' P.proper Q.proper hB C
  have fr' : ∀ s ∈ Ioo c d, ∀ t : ℝ, s ∈ Ioo (0 : ℝ) 1 → t = N29_5Fin.lt s → L t ∉ range (ext E) := by
    rintro s hs _ hsI rfl ⟨u, hu⟩
    obtain ⟨y, hy, rfl⟩ := N29_5Fin.exists_lt u
    exact fr s hs y ⟨hy.1.le, hy.2.le⟩ (by rw [lineArc_mid hsI, lineArc_mid hy, hu])
  obtain ⟨hc, hd, h0, h3⟩ := times (F := L) C.tlt C.t0 C.t1 fr' h1
  have ha : a ∈ Ioo (0 : ℝ) 1 := mem_Ioo_of_Diam C.s0I (C.opening ▸ lineArc_mem hc)
  have hb : b ∈ Ioo (0 : ℝ) 1 := mem_Ioo_of_Diam C.s1I (C.closing ▸ lineArc_mem hd)
  have T := ends_of C ha hb
  refine ⟨a, b, c, d, by rw [(T.plane P.proper Q.proper hB).2]; exact hzJ, T, fun t ht => h2 t ⟨h0.trans ht.1, ht.2.trans h3⟩,
    fun t ht => ?_, T.fst, T.snd, T.ab⟩
  obtain ⟨x, hx, rfl⟩ := N29_5Fin.exists_lt t
  exact fr' x ⟨(lt_strictMono.lt_iff_lt hc hx).1 ht.1, (lt_strictMono.lt_iff_lt hx hd).1 ht.2⟩ _ hx rfl

end Press

end IGBlueprint.Lib.N78_Myk
