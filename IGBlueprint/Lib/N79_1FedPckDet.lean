import IGBlueprint.Lib.N79_1FedPckScl
import IGBlueprint.Lib.N62_6FinPkt
import IGBlueprint.Lib.N62_7FinFac

/-!
# Node 79.1, the pocket theorem: excursions, pockets and gates of given curves

`consec`: two consecutive contacts of a chord with one ray are the ends of a pocket. `foot_of`: a curve which starts on the base of a pocket and first meets the chord in the
open half-plane has a last real point before this meeting, on the base. `HasGate`: a gate, with the two sets it must avoid and meet; it does not depend on the clock.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (Good contacts contacts_compact contact_order shore shore_cases gap_left height_base left_contacts left_base height_abs)
open IGBlueprint.Lib.N3_2 (heightOf)
open IGBlueprint.Lib.N62_7Fin (Clk)

local notation "I" => unitInterval

variable {c : Curve} {p : Pocket} {σ : Side} {T₁ T₂ : ℝ}

theorem abs_of_height {a b : ℝ} (h : heightOf (realPt a) < heightOf (realPt b)) : |a| < |b| := by
  by_contra hn
  rcases (not_lt.1 hn).lt_or_eq with h1 | h1
  · exact absurd (height_abs h1) (not_lt.2 h.le)
  · rw [N3_2.height_real, N3_2.height_real, ← sq_abs a, ← sq_abs b, h1] at h
    exact lt_irrefl _ h

/-- A real contact before the end. -/
theorem contact_real (hc : Good c) {t : ℝ} (ht : t ∈ contacts σ c) (h1 : t < 1) : ∃ a : ℝ, 0 ≤ σ.sign * a ∧ c.run t = realPt a := by
  rcases shore_cases ht.2 with e | h
  · have : t = 1 := hc.1 ht.1 ⟨zero_le_one, le_rfl⟩ (e.trans (show pole = c.run 1 from hc.2.2.1.symm))
    linarith
  · exact h

theorem sign_abs' {a : ℝ} (h : 0 ≤ σ.sign * a) : σ.sign * a = |a| := by cases σ <;> simp only [Side.sign] at h ⊢
                                                                        · rw [abs_of_nonpos (by linarith)]; ring
                                                                        · rw [abs_of_nonneg (by linarith)]; ring

theorem mem_shore {a : ℝ} (h : 0 ≤ σ.sign * a) : realPt a ∈ shore σ := by
  rcases h.eq_or_lt with h | h
  · have h0 : a = 0 := by cases σ <;> simp only [Side.sign] at h <;> linarith
    rw [h0]; exact N14_1.zero_mem_closure_ray _
  · exact subset_closure ⟨a, h, rfl⟩

/-- **Consecutive contacts are the ends of a pocket.** -/
theorem consec (hc : Good c) (h1 : T₁ ∈ contacts σ c) (h2 : T₂ ∈ contacts σ c) (h12 : T₁ < T₂) (h2' : T₂ < 1) (hgap : ∀ u ∈ Ioo T₁ T₂, u ∉ contacts σ c) :
    ∃ p : Pocket, p.ofChord c ∧ p.side = σ ∧ p.first = T₁ ∧ p.last = T₂ := by
  obtain ⟨a, ha, ea⟩ := contact_real hc h1 (h12.trans h2')
  obtain ⟨b, hb, eb⟩ := contact_real hc h2 h2'
  have hord := contact_order (σ := σ) hc
  have hab : |a| < |b| := by
    have := hord h1 h2 h12
    simp only [Function.comp, ea, eb] at this
    exact abs_of_height this
  set x := (a + b) / 2 with hx
  have hxs : σ.sign * x = (|a| + |b|) / 2 := by rw [← sign_abs' ha, ← sign_abs' hb, hx]; ring
  have hx0 : 0 < σ.sign * x := by rw [hxs]; linarith [abs_nonneg a]
  have hxa : |x| = (|a| + |b|) / 2 := by rw [← hxs, sign_abs' hx0.le]
  have hh1 : heightOf (c.run T₁) < heightOf (realPt x) := by rw [ea]; exact height_abs (by linarith)
  have hh2 : heightOf (realPt x) < heightOf (c.run T₂) := by rw [eb]; exact height_abs (by linarith)
  have hoff : realPt x ∉ c.trace := by
    rintro ⟨u, hu, he⟩
    have huc : u ∈ contacts σ c := ⟨hu, by rw [mem_preimage, he]; exact mem_shore hx0.le⟩
    refine hgap u ⟨?_, ?_⟩ huc
    · by_contra hn
      exact absurd (hord.monotoneOn huc h1 (not_lt.1 hn)) (not_le.2 (by simpa [he] using hh1))
    · by_contra hn
      exact absurd (hord.monotoneOn h2 huc (not_lt.1 hn)) (not_le.2 (by simpa [he] using hh2))
  obtain ⟨p, hp, hs, h3, h4, -⟩ := N62_6Fin.pocket_between hc h1 h2 hx0 hoff hh1 hh2
  obtain ⟨c1, c2⟩ := left_contacts hp hs
  have h5 := hp.2.1
  refine ⟨p, hp, hs, ?_, ?_⟩
  · rcases h3.eq_or_lt with h | h
    · exact h.symm
    · exact absurd c1 (hgap _ ⟨h, h5.trans_le h4⟩)
  · rcases h4.eq_or_lt with h | h
    · exact h
    · exact absurd c2 (hgap _ ⟨h3.trans_lt h5, h⟩)

/-- The points of the base are between the ends. -/
theorem base_abs (hc : Good c) (hp : p.ofChord c) {z : ℝ} (hz : realPt z ∈ p.base) :
    0 < p.side.sign * z ∧ (∀ a, c.run p.first = realPt a → |a| < |z|) ∧ ∀ b, c.run p.last = realPt b → |z| < |b| := by
  have hb := height_base hc hp rfl
  have h1 : heightOf (realPt z) ∈ Ioo (heightOf (c.run p.first)) (heightOf (c.run p.last)) := hb ▸ mem_image_of_mem _ hz
  obtain ⟨z', hz', he⟩ := hp.2.2.2.2.2.1 hz
  have : z' = z := by exact_mod_cast OnePoint.coe_injective he
  exact ⟨this ▸ hz', fun a ha => abs_of_height (ha ▸ h1.1), fun b hb => abs_of_height (hb ▸ h1.2)⟩

theorem real_not_half (a : ℝ) : realPt a ∉ half := fun h => (N4_5B.realPt_mem_frontier a).2 h

theorem half_or_real {q : Sph} (h : q ∈ closure half) (hp : q ≠ pole) : q ∈ half ∨ ∃ a : ℝ, q = realPt a := by
  rcases N5_2Fin.closure_half_cases' h with h | h | h
  · exact .inl h
  · exact absurd h hp
  · obtain ⟨x, hx⟩ := h; exact .inr ⟨x, hx⟩

/-- **The last real point before the first meeting.** -/
theorem foot_of (hp : p.ofChord c) {D : ℝ → Sph} (hD : ContinuousOn D I) (h0 : D 0 ∈ p.base) (hin : ∀ t ∈ I, D t ∈ closure half) {t : ℝ} (ht : t ∈ I)
    (hav : ∀ r ∈ Ico 0 t, D r ∉ c.trace) (hpole : ∀ r ∈ Icc 0 t, D r ≠ pole) (hth : D t ∈ half) :
    ∃ a ∈ Ico 0 t, ∃ f : ℝ, D a = realPt f ∧ realPt f ∈ p.base ∧ ∀ u ∈ Ioo a t, D u ∈ half := by
  have hcl : IsClosed (halfᶜ : Set Sph) := (OnePoint.isOpenMap_coe _ (isOpen_lt continuous_const Complex.continuous_im)).isClosed_compl
  have hK : IsCompact (Icc 0 t ∩ D ⁻¹' halfᶜ) :=
    isCompact_Icc.of_isClosed_subset ((hD.mono (Icc_subset_Icc le_rfl ht.2)).preimage_isClosed_of_isClosed isClosed_Icc hcl) inter_subset_left
  obtain ⟨b0, hb0, hb0'⟩ := hp.2.2.2.2.2.1 h0
  obtain ⟨a, ha, hmax⟩ := hK.exists_isGreatest ⟨0, ⟨le_rfl, ht.1⟩, by show D 0 ∉ half; rw [← hb0']; exact real_not_half _⟩
  have hat : a < t := lt_of_le_of_ne ha.1.2 fun e => ha.2 (e ▸ hth)
  have haI : a ∈ I := ⟨ha.1.1, ha.1.2.trans ht.2⟩
  obtain ⟨f, hf⟩ := (half_or_real (hin a haI) (hpole a ha.1)).resolve_left ha.2
  have h1 := N5_2Fin.stay hp hD h0 hin haI fun r hr => hav r ⟨hr.1, hr.2.trans hat⟩
  refine ⟨a, ⟨ha.1.1, hat⟩, f, hf, ?_, fun u hu => ?_⟩
  · rcases N6_6Region.closed_cases hp h1 with h | h | ⟨u, hu, h⟩
    · exact absurd (N6_6Region.dom_in hp h).1 ha.2
    · exact hf ▸ h
    · exact absurd (h ▸ ⟨u, ⟨hp.1.trans hu.1, hu.2.trans hp.2.2.1⟩, rfl⟩) (hav a ⟨ha.1.1, hat⟩)
  · by_contra hn
    exact absurd (hmax ⟨⟨ha.1.1.trans hu.1.le, hu.2.le⟩, hn⟩) (not_le.2 hu.1)

/-- After a real contact followed by a piece in the open half-plane, there is a gap of the contacts on the same ray. -/
theorem gap_after (hc : Good c) {a t f : ℝ} (ha : 0 ≤ a) (hat : a < t) (ht : t ≤ 1) (hf : 0 ≤ σ.sign * f) (haf : c.run a = realPt f) (hin : ∀ u ∈ Ioo a t, c.run u ∈ half) :
    ∃ b > |f|, ∀ x ∈ Ioo |f| b, x ∉ Cts σ c := by
  have hac : a ∈ contacts σ c := ⟨⟨ha, hat.le.trans ht⟩, by rw [mem_preimage, haf]; exact mem_shore hf⟩
  have hsh : ∀ u ∈ contacts σ c, c.run u ∉ half := fun u hu h => by
    rcases shore_cases hu.2 with e | ⟨x, -, e⟩
    · rw [e] at h; obtain ⟨z, -, hz⟩ := h; exact OnePoint.coe_ne_infty _ hz
    · rw [e] at h; exact real_not_half _ h
  have hord := contact_order (σ := σ) hc
  obtain ⟨T, hT, hmin⟩ := ((contacts_compact σ c).inter_right isClosed_Ici : IsCompact (contacts σ c ∩ Ici t)).exists_isLeast
    ⟨1, (N5_3Fin.end_contacts hc.2).2, ht⟩
  -- the contacts in the gap come before `T`
  have key : ∀ x > |f|, x ∈ Cts σ c → ∃ u ∈ contacts σ c, T ≤ u ∧ c.run u = realPt (σ.sign * x) := by
    intro x hx ⟨u, hu, he⟩
    have hx0 : 0 ≤ x := (abs_nonneg f).trans hx.le
    have hss : σ.sign * (σ.sign * x) = x := by rw [← mul_assoc, N6_6.sign_mul_self, one_mul]
    have huc : u ∈ contacts σ c := ⟨hu, by rw [mem_preimage, he]; exact mem_shore (by rw [hss]; exact hx0)⟩
    have hau : a < u := by
      by_contra hn
      have h1 := hord.monotoneOn huc hac (not_lt.1 hn)
      simp only [Function.comp, he, haf] at h1
      have h2 : |σ.sign * x| = x := by rw [← sign_abs' (by rw [hss]; exact hx0), hss]
      exact absurd (height_abs (by rw [h2]; exact hx)) (not_lt.2 h1)
    refine ⟨u, huc, hmin ⟨huc, ?_⟩, he⟩
    by_contra hn
    exact hsh u huc (hin u ⟨hau, not_le.1 hn⟩)
  rcases hT.1.1.2.lt_or_eq with h1 | h1
  · obtain ⟨b, hb, eb⟩ := contact_real hc hT.1 h1
    have hfb : |f| < |b| := by
      have := hord hac hT.1 (hat.trans_le hT.2)
      simp only [Function.comp, haf, eb] at this
      exact abs_of_height this
    refine ⟨|b|, hfb, fun x hx hxc => ?_⟩
    obtain ⟨u, hu, hTu, he⟩ := key x hx.1 hxc
    have h2 := hord.monotoneOn hT.1 hu hTu
    simp only [Function.comp, he, eb] at h2
    have hss : σ.sign * (σ.sign * x) = x := by rw [← mul_assoc, N6_6.sign_mul_self, one_mul]
    have h3 : |σ.sign * x| = x := by rw [← sign_abs' (by rw [hss]; exact (abs_nonneg f).trans hx.1.le), hss]
    exact absurd (height_abs (by rw [h3]; exact hx.2)) (not_lt.2 h2)
  · refine ⟨|f| + 1, by linarith, fun x hx hxc => ?_⟩
    obtain ⟨u, hu, hTu, he⟩ := key x hx.1 hxc
    have h2 : u = 1 := le_antisymm hu.1.2 (h1 ▸ hTu)
    rw [h2, show c.run 1 = pole from hc.2.2.1] at he
    exact OnePoint.infty_ne_coe _ he

/-! ### Gates of functions -/

theorem clk_strict {L : Curve} {D : ℝ → Sph} {ψ : ℝ → ℝ} (hψ : Clk ψ) (h : ∀ u ∈ Icc (0:ℝ) 1, L.run (ψ u) = D u) (hD : InjOn D (Icc 0 1)) :
    StrictMonoOn ψ (Icc 0 1) := fun u hu v hv e =>
  lt_of_le_of_ne (hψ.mono hu hv e.le) fun e' => e.ne (hD hu hv (by rw [← h u hu, ← h v hv, e']))

/-- A gate of `D`: from the real point `f` at the time `a` to a point of `T₀` at the time `t`, off `T` before `t` and through the open half-plane in between, and all of `D` until `t` is
in the ball. -/
def HasGate (T T₀ : Set Sph) (D : ℝ → Sph) (Y ρ f : ℝ) : Prop :=
  ∃ a t : ℝ, 0 ≤ a ∧ a < t ∧ t < 1 ∧ D a = realPt f ∧ D a ∉ T ∧ (∀ u ∈ Ioo a t, D u ∈ half ∧ D u ∉ T) ∧ D t ∈ T₀ ∧ D t ∈ half ∧ ∀ u ∈ Icc (0:ℝ) t, D u ∈ pt '' ball (Y:ℂ) ρ

variable {T T₀ : Set Sph} {D : ℝ → Sph} {L : Curve} {Y ρ f : ℝ} {ψ : ℝ → ℝ}

/-- From the clock of `D` to the clock of the curve. -/
theorem HasGate.push (hψ : Clk ψ) (h : ∀ u ∈ Icc (0:ℝ) 1, L.run (ψ u) = D u) (hend : D 1 ∉ pt '' ball (Y:ℂ) ρ) (g : HasGate T T₀ D Y ρ f) : HasGate T T₀ L.run Y ρ f := by
  obtain ⟨a, t, h0, hat, h1, ha, haT, hin, hT, hh, hs⟩ := g
  have haI : a ∈ Icc (0:ℝ) 1 := ⟨h0, (hat.trans h1).le⟩
  have htI : t ∈ Icc (0:ℝ) 1 := ⟨h0.trans hat.le, h1.le⟩
  have h1I : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have k1 : ψ a < ψ t := lt_of_le_of_ne (hψ.mono haI htI hat.le) fun e => by
    have := h a haI; rw [e, h t htI, ha] at this
    exact real_not_half f (this ▸ hh)
  have k2 : ψ t < 1 := lt_of_le_of_ne (hψ.maps htI).2 fun e => by
    obtain ⟨u, hu, hu1⟩ := hψ.surj h1I
    have e1 : ψ 1 = 1 := le_antisymm (hψ.maps h1I).2 (hu1.symm.le.trans (hψ.mono hu h1I hu.2))
    refine hend ?_
    rw [← h 1 h1I, e1, ← e, h t htI]
    exact hs t ⟨htI.1, le_rfl⟩
  have key : ∀ u' ∈ Icc (0:ℝ) 1, ∃ u ∈ Icc (0:ℝ) 1, ψ u = u' := fun u' hu' => hψ.surj hu'
  refine ⟨ψ a, ψ t, (hψ.maps haI).1, k1, k2, (h a haI).trans ha, by rw [h a haI]; exact haT, fun u' hu' => ?_, h t htI ▸ hT, h t htI ▸ hh, fun u' hu' => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := key u' ⟨(hψ.maps haI).1.trans hu'.1.le, hu'.2.le.trans k2.le⟩
    rw [h u hu]
    refine hin u ⟨?_, ?_⟩
    · by_contra hn; exact absurd (hψ.mono hu haI (not_lt.1 hn)) (not_le.2 hu'.1)
    · by_contra hn; exact absurd (hψ.mono htI hu (not_lt.1 hn)) (not_le.2 hu'.2)
  · obtain ⟨u, hu, rfl⟩ := key u' ⟨hu'.1, hu'.2.trans k2.le⟩
    rw [h u hu]
    rcases le_or_gt u t with h3 | h3
    · exact hs u ⟨hu.1, h3⟩
    · have : ψ u = ψ t := le_antisymm hu'.2 (hψ.mono htI hu h3.le)
      rw [← h u hu, this, h t htI]; exact hs t ⟨htI.1, le_rfl⟩

/-- From the clock of the curve to the clock of `D`, for an injective `D`. -/
theorem HasGate.pull (hψ : Clk ψ) (h : ∀ u ∈ Icc (0:ℝ) 1, L.run (ψ u) = D u) (hD : InjOn D (Icc 0 1)) (g : HasGate T T₀ L.run Y ρ f) : HasGate T T₀ D Y ρ f := by
  obtain ⟨a', t', h0, hat, h1, ha, haT, hin, hT, hh, hs⟩ := g
  obtain ⟨a, haI, rfl⟩ := hψ.surj (show a' ∈ Icc (0:ℝ) 1 from ⟨h0, (hat.trans h1).le⟩)
  obtain ⟨t, htI, rfl⟩ := hψ.surj (show t' ∈ Icc (0:ℝ) 1 from ⟨h0.trans hat.le, h1.le⟩)
  have h1I : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have inj : ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, ψ u = ψ v → u = v := fun u hu v hv e => hD hu hv (by rw [← h u hu, ← h v hv, e])
  have hmono : ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, u < v → ψ u < ψ v := fun u hu v hv e =>
    lt_of_le_of_ne (hψ.mono hu hv e.le) fun e' => e.ne (inj u hu v hv e')
  have k1 : a < t := by by_contra hn; exact absurd (hψ.mono htI haI (not_lt.1 hn)) (not_le.2 hat)
  have k2 : t < 1 := lt_of_le_of_ne htI.2 fun e => by
    obtain ⟨u, hu, hu1⟩ := hψ.surj h1I
    have e1 : ψ 1 = 1 := le_antisymm (hψ.maps h1I).2 (hu1.symm.le.trans (hψ.mono hu h1I hu.2))
    rw [e, e1] at h1; exact lt_irrefl _ h1
  refine ⟨a, t, haI.1, k1, k2, by rw [← h a haI]; exact ha, by rw [← h a haI]; exact haT, fun u hu => ?_, by rw [← h t htI]; exact hT, by rw [← h t htI]; exact hh, fun u hu => ?_⟩
  · have huI : u ∈ Icc (0:ℝ) 1 := ⟨haI.1.trans hu.1.le, hu.2.le.trans htI.2⟩
    rw [← h u huI]; exact hin _ ⟨hmono a haI u huI hu.1, hmono u huI t htI hu.2⟩
  · have huI : u ∈ Icc (0:ℝ) 1 := ⟨hu.1, hu.2.trans htI.2⟩
    rw [← h u huI]; exact hs _ ⟨(hψ.maps huI).1, hψ.mono huI htI hu.2⟩

end IGBlueprint.Lib.N79_1Fed
