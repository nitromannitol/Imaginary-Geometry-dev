import IGBlueprint.Lib.N11_4SqfWal
import IGBlueprint.Lib.N11_4SqfFee
import IGBlueprint.Lib.N11_4SdjFin
import IGBlueprint.Lib.N11_4SchPar

/-! # Node 11.4, the middle of a walk: `EdgeStep`

With all gates shut the last domain is bounded by what the records see. The line of the state has the middle on one side and the flank on the other. The path is seen from
its end down to the foot of gate 1 (side of the middle), and to the foot of gate 0 if there is one (side of the flank); from there the line goes on, behind the gate, on the
middle or on the flank, up to the feet of gate 2. All feet are on the records, and the records are arcs. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqf
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Sde
open IGBlueprint.Lib.N11_4Sda
open IGBlueprint.Lib.N11_4Sdj (Geo)

local notation "I" => Icc (0 : ℝ) 1

variable {A : Scheme} {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {z : Pt}

/-- The path after a point on the record is seen, with the first walk on it. -/
theorem path_recs (G : Geo Φ) (B : Strand.Based Φ.p Φ.L A Φ.a Φ.J₀) (h : Ready Φ N₀ B₀ z) (hi : z.μ ≠ .idle) {σ : Side} {F X : ℝ → Sph}
    (Q : Pl z.d.region (lne z σ) z.P.run F X) (hX : X '' I = z.x.trace) {p s : ℝ} (hp : p ∈ I) (hps : p ≤ s) (hs : s ≤ 1) (hr : Recs Φ z (z.P.run p))
    (hw : ¬Boxed Φ.i Φ.a Φ.u → z.P.run p ∈ wal Φ z.y) : Recs Φ z (z.P.run s) := by
  have hsI : s ∈ I := ⟨hp.1.trans hps, hs⟩
  have sP : z.P.Simple := (P_eq h hi).1 ▸ h.way.simple
  obtain ⟨σ', τ, P⟩ := clk_P G B h hi
  have hσ : σ' ≤ p := by
    have := hr.p ⟨p, hp, rfl⟩
    rw [P.seen] at this
    obtain ⟨x, hx, e⟩ := this
    exact sP ⟨P.s0.1.trans hx.1, hx.2⟩ hp e ▸ hx.1
  have hrec : z.P.run s ∈ recP z := P.seen ▸ ⟨s, ⟨hσ.trans hps, hs⟩, rfl⟩
  rcases hps.eq_or_lt with rfl | hlt
  · exact hr
  refine ⟨fun hx => ?_, fun _ => hrec, fun hy => ?_⟩
  · rw [← hX] at hx
    obtain ⟨q, hq, e⟩ := hx
    exact absurd (Q.PX s hsI q hq e.symm).1 (hp.1.trans_lt hlt).ne'
  · cases hf : Φ.i
    · have eq := N11_4Sha.wal_down hf z.y
      obtain ⟨r₀, r₁, C⟩ := clk_y G hf h
      rw [eq] at hy
      rw [recW_sn hf]
      have := path_sn G hf h hi C P hp hsI hps hrec hy fun hB => ⟨eq ▸ hw hB, ?_⟩
      · rwa [hf] at this
      · rcases hr.w (hw hB) with k | k
        · rwa [recW_sn hf] at k
        · exact absurd k.1 hB
    · exact .inl (recW_up hf hy)
where
  recW_sn (hf : Φ.i = false) : recW Φ z = Sn Φ z.y := by
    unfold recW Sn; rw [ite_eq_right (by simp [hf])]; rfl
  recW_up (hf : Φ.i = true) {q : Sph} (hq : q ∈ wal Φ z.y) : q ∈ recW Φ z := by
    unfold recW; rw [ite_eq_left hf]; exact .inl hq

/-- The flank between two feet is seen. -/
theorem flank_recs (G : Geo Φ) (h : Ready Φ N₀ B₀ z) {t₀ t t₂ : ℝ} (h0 : t₀ ∈ I) (h2 : t₂ ∈ I) (h01 : t₀ ≤ t) (h12 : t ≤ t₂)
    (hw : ¬Boxed Φ.i Φ.a Φ.u → fr Φ.a (flk Φ z.x z.y Φ.s) t₀ ∉ wnd Φ Φ.a) (hs : fr Φ.a (flk Φ z.x z.y Φ.s) t₂ ∈ recW Φ z) :
    fr Φ.a (flk Φ z.x z.y Φ.s) t ∈ recW Φ z := by
  have ht : t ∈ I := ⟨h0.1.trans h01, h12.trans h2.2⟩
  cases hf : Φ.i
  · have eq : flk Φ z.x z.y Φ.s = z.y := N11_4Sdo.flk_down hf _ _
    rw [eq] at hw hs ⊢
    obtain ⟨r₀, r₁, C⟩ := clk_y G hf h
    rw [path_recs.recW_sn hf] at hs ⊢
    exact flank_sn G hf h C h0 h2 h01 h12 hw hs
  · refine path_recs.recW_up hf ?_
    rw [← wal_flk z.x z.y, ← fr_img Φ.a]
    exact mem_image_of_mem _ ht

variable {Dm : ℝ}

/-- **The last domain is bounded by what the records see.** -/
theorem edgeAt (T : N11_4Sch.Site Φ Dm) (N₀ : ℕ) (B₀ : ℝ) (N : ℕ) (B δ H : ℝ) (hg0 : ∀ z, Ready Φ N₀ B₀ z → z.d.goal ∉ z.P.trace) : EdgeAt Φ N₀ B₀ N B δ H := by
  intro g E hg c z hz hi q hq hb
  have h := hz.1
  have G := T.geo
  obtain ⟨σ, Q⟩ := pl_of h hi (hg0 z h)
  set F := fr Φ.a (flk Φ z.x z.y Φ.s) with hF
  set X := fr Φ.a z.x with hX
  have hXi : X '' I = z.x.trace := fr_img _ _
  have hFi : F '' I = wal Φ z.y := by rw [hF, fr_img, wal_flk]
  have a1 := act_one z
  have a2 := act_two z
  have m40 : (⟨4, 0⟩ : ℂ) ∈ long := ⟨by norm_num, by norm_num⟩
  have m41 : (⟨4, 1⟩ : ℂ) ∈ long := ⟨by norm_num, by norm_num⟩
  -- the place on the line
  obtain ⟨x, hx, eq, hxc⟩ := seen_line h.good (last_in c hz a2).2 hq (disjoint_left.1 (reg_off h) hb)
  set r := σ.sign * x with hr
  have er : q = lne z σ r := by rw [eq, hr]; unfold lne; rw [sgq]
  -- the feet of a gate, the one on the first bank first
  have ft : ∀ j, Act j z → ∃ a b : ℝ, |a| < 1 ∧ |b| < 1 ∧ lne z σ a ∈ bk₁ Φ j z ∧ lne z σ b ∈ bk₂ Φ j z ∧ Recs Φ z (lne z σ a) ∧ Recs Φ z (lne z σ b) ∧
      lne z σ a ∈ g j (key Φ z) '' long ∧ lne z σ b ∈ g j (key Φ z) '' long ∧ (farOf j = false → 0 < a * b) ∧ (farOf j = true → a * b < 0) ∧ Leaves (farOf j) a b r := by
    intro j hj
    have f := hg.fit z hz j hj
    obtain ⟨a, b, ha, hb, ea, eb, s1, s2, s3⟩ := feet h.good f.cuts σ (last_in c hz hj).1
    have s4 := s3 x hx hxc
    have ra : Recs Φ z (lne z σ a) := by unfold lne; rw [ea]; exact hg.onRec z hz hi j hj _ m40 (.inl rfl)
    have rb : Recs Φ z (lne z σ b) := by unfold lne; rw [eb]; exact hg.onRec z hz hi j hj _ m41 (.inr rfl)
    have ga : lne z σ a ∈ g j (key Φ z) '' long := ⟨_, m40, ea.symm⟩
    have gb : lne z σ b ∈ g j (key Φ z) '' long := ⟨_, m41, eb.symm⟩
    rcases f.rails with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · exact ⟨a, b, ha, hb, by unfold lne; rw [ea]; exact k1 _ m40 rfl, by unfold lne; rw [eb]; exact k2 _ m41 rfl, ra, rb, ga, gb, s1, s2, s4⟩
    · refine ⟨b, a, hb, ha, by unfold lne; rw [eb]; exact k1 _ m41 rfl, by unfold lne; rw [ea]; exact k2 _ m40 rfl, rb, ra, gb, ga, fun k => mul_comm a b ▸ s1 k,
        fun k => mul_comm a b ▸ s2 k, ?_⟩
      unfold Leaves at s4 ⊢
      split_ifs at s4 ⊢
      · exact s4.symm
      · exact fun k => s4 k.symm
  -- on which side a point lies
  have goal_not : ∀ j, Act j z → lne z σ 1 ∉ g j (key Φ z) '' long := fun j hj k => by
    have e : lne z σ 1 = z.d.goal := by unfold lne; rw [mul_one, lin_out (by cases σ <;> simp [Side.sign])]; rfl
    exact (hg.fit z hz j hj).cuts.goal (e ▸ k)
  have pos_x : ∀ {a : ℝ}, |a| < 1 → lne z σ a ∈ z.x.openTrace → 0 < a := fun {a} ha k => by
    have hx' : lne z σ a ∈ X '' I := hXi ▸ open_sub _ k
    by_contra hn
    have hn := not_lt.1 hn
    have hP : lne z σ a ∉ z.P.trace := fun k' => disjoint_left.1 h.way.off ((P_eq h hi).1 ▸ k') k
    have hW : lne z σ a ∉ wal Φ z.y := fun k' => disjoint_left.1 (wal_mid h) k' k
    have hab := abs_lt.1 ha
    rcases Q.bF (-a) ⟨by linarith, by linarith⟩ with ⟨p, hp, e⟩ | ⟨p, hp, e⟩
    · rw [neg_neg] at e; exact hP ⟨p, hp, e.symm⟩
    · rw [neg_neg] at e; exact hW (hFi ▸ ⟨p, hp, e.symm⟩)
  have neg_w : ∀ {a : ℝ}, |a| < 1 → ∀ j, Act j z → lne z σ a ∈ g j (key Φ z) '' long → lne z σ a ∈ wal Φ z.y \ z.P.trace → a < 0 := fun {a} ha j hj hga k => by
    by_contra hn
    have hn := not_lt.1 hn
    have hab := abs_lt.1 ha
    rcases Q.bX a ⟨hn, hab.2.le⟩ with ⟨p, hp, e⟩ | ⟨p, hp, e⟩
    · exact k.2 ⟨p, hp, e.symm⟩
    · obtain ⟨u, hu, e'⟩ : lne z σ a ∈ F '' I := hFi ▸ k.1
      rcases Q.FX u hu p hp (e'.trans e) with ⟨-, h2⟩ | ⟨-, h2⟩
      · refine k.2 ⟨0, i0, ?_⟩
        rw [e, h2]; exact Q.P0
      · refine goal_not j hj ?_
        rw [Q.H1, ← h2, ← e]; exact hga
  have xI : x ∈ Icc (-1 : ℝ) 1 := hx
  have rI : r ∈ Icc (-1 : ℝ) 1 := by
    have : |r| ≤ 1 := by
      have h1 : |r| = |x| := by rw [hr]; cases σ <;> simp [Side.sign]
      rw [h1]; exact abs_le.2 hx
    exact abs_le.1 this
  -- gate 2
  obtain ⟨a, b, ha, hb', ka, kb, ra, rb, ga, gb, -, s2, le2⟩ := ft 2 a2
  have ab2 := s2 rfl
  have ka' : lne z σ a ∈ z.x.openTrace := by simpa [bk₁] using ka
  have kb' : lne z σ b ∈ wal Φ z.y \ z.P.trace := by simpa [bk₂] using kb
  have a0 : 0 < a := pos_x ha ka'
  have b0 : b < 0 := neg_w hb' 2 a2 gb kb'
  have la : r ≤ a ∧ b ≤ r := by
    unfold Leaves at le2
    rw [ite_eq_left (show farOf 2 = true by simp [farOf])] at le2
    rcases le2 with k | k
    · linarith [k.1, k.2]
    · exact ⟨k.2, k.1⟩
  have aI := abs_lt.1 ha
  have bI := abs_lt.1 hb'
  rw [er]
  rcases le_or_gt 0 r with r0 | r0
  · -- the side of the middle
    obtain ⟨c₁, d₁, hc₁, hd₁, kc, kd, rc, rd, gc, gd, s1, -, le1⟩ := ft 1 a1
    have cd := s1 rfl
    have kc' : lne z σ c₁ ∈ z.x.openTrace := by simpa [bk₁] using kc
    have c0 : 0 < c₁ := pos_x hc₁ kc'
    have d0 : 0 < d₁ := pos_of_mul_pos_right (by linarith : 0 < c₁ * d₁) c0.le
    have cI := abs_lt.1 hc₁
    have dI := abs_lt.1 hd₁
    have rI' : r ∈ I := ⟨r0, rI.2⟩
    -- the foot on the path
    have kdP : lne z σ d₁ ∈ z.P.trace ∧ (¬Boxed Φ.i Φ.a Φ.u → lne z σ d₁ ∈ wal Φ z.y) := by
      by_cases hB : Boxed Φ.i Φ.a Φ.u
      · have : lne z σ d₁ ∈ z.u.1.trace := by simpa [bk₂, hB] using kd
        exact ⟨recP_sub h hi (.inl this), fun k => absurd hB k⟩
      · have : lne z σ d₁ ∈ z.P.trace ∩ wal Φ z.y := by simpa [bk₂, hB] using kd
        exact ⟨this.1, fun _ => this.2⟩
    obtain ⟨p, hp, ep⟩ := kdP.1
    obtain ⟨u, hu, eu⟩ : lne z σ c₁ ∈ X '' I := hXi ▸ open_sub _ kc'
    have out := le1
    unfold Leaves at out
    rw [ite_eq_right (show ¬farOf 1 = true by simp [farOf])] at out
    rcases le_or_gt r d₁ with k | k
    · obtain ⟨p', hp', e⟩ := Q.x₁ rI' ⟨d0.le, dI.2.le⟩ k hp ep.symm
      rw [e]
      exact path_recs G T.base₀ h hi Q hXi hp hp'.1 hp'.2 (ep ▸ rd) fun hB => ep ▸ kdP.2 hB
    · have cr : c₁ ≤ r := by
        by_contra k'
        exact out (.inr ⟨k, not_le.1 k'⟩)
      obtain ⟨v, hv, ev⟩ := Q.x₂ ⟨c0.le, cI.2.le⟩ rI' cr hu eu.symm
      obtain ⟨w, hw, ew⟩ : lne z σ a ∈ X '' I := hXi ▸ open_sub _ ka'
      obtain ⟨w', hw', ew'⟩ := Q.x₂ rI' ⟨a0.le, aI.2.le⟩ la.1 ⟨hu.1.trans hv.1, hv.2⟩ ev
      have ww : w' = w := Q.iX ⟨hu.1.trans (hv.1.trans hw'.1), hw'.2⟩ hw (ew'.symm.trans ew.symm)
      have hvw : v ≤ w := ww ▸ hw'.1
      have u0 : 0 < u := hu.1.lt_of_ne fun k' => by
        have k1 : z.P.run 0 ∈ (way z.u z.m).trace := (P_eq h hi).1 ▸ (⟨0, i0, rfl⟩ : z.P.run 0 ∈ z.P.trace)
        have k2 : z.P.run 0 ∈ z.x.openTrace := by rw [Q.P0, k', eu]; exact kc'
        exact disjoint_left.1 h.way.off k1 k2
      have w1 : w ≠ 1 := fun k' => goal_not 2 a2 (by rw [Q.H1, ← k', ew]; exact ga)
      have vI : v ∈ I := ⟨hu.1.trans hv.1, hv.2⟩
      rw [ev]
      refine ⟨fun _ => ?_, fun k' => ?_, fun k' => ?_⟩
      · exact recX_conv h hu hw hv.1 hvw (show X u ∈ _ from eu ▸ rc.x (open_sub _ kc')) (show X w ∈ _ from ew ▸ ra.x (open_sub _ ka'))
      · obtain ⟨p', hp', e⟩ := k'
        exact absurd (Q.PX p' hp' v vI e).2 (u0.trans_le hv.1).ne'
      · rw [← hFi] at k'
        obtain ⟨t, ht, e⟩ := k'
        rcases Q.FX t ht v vI e with ⟨-, k'⟩ | ⟨-, k'⟩
        · exact absurd k' (u0.trans_le hv.1).ne'
        · exact absurd (le_antisymm hw.2 (k' ▸ hvw)) w1
  · -- the side of the flank
    obtain ⟨t₂, ht₂, e₂⟩ : lne z σ b ∈ F '' I := hFi ▸ kb'.1
    have r1 : -r ∈ I := ⟨by linarith, by linarith [rI.1]⟩
    have b1 : -b ∈ I := ⟨by linarith, by linarith [bI.1]⟩
    have rb1 : -r ≤ -b := by linarith [la.2]
    have hb2 : lne z σ (- -b) = F t₂ := by rw [neg_neg]; exact e₂.symm
    have t21 : t₂ ≠ 1 := fun k => goal_not 2 a2 (by rw [Q.H1, ← Q.F1, ← k, e₂]; exact gb)
    have sW : F t₂ ∈ recW Φ z := by
      rw [e₂]
      exact (rb.w kb'.1).resolve_right fun k => kb'.2 k.2.2
    -- a point of the flank between the feet
    have fin : ∀ t₀ ∈ I, ∀ t ∈ I, t₀ ≤ t → lne z σ (- -r) = F t → (¬Boxed Φ.i Φ.a Φ.u → F t₀ ∉ wnd Φ Φ.a) → (F t ∈ z.P.trace → F t = z.P.run 1) → Recs Φ z (lne z σ r) := by
      intro t₀ ht₀ t ht h01 e hw hP
      have h12 : t ≤ t₂ := Q.f₄ r1 b1 rb1 ht₂ ht hb2 e
      rw [neg_neg] at e
      rw [e]
      refine ⟨fun k => ?_, fun k => ?_, fun _ => .inl (flank_recs G h ht₀ ht₂ h01 h12 hw sW)⟩
      · rw [← hXi] at k
        obtain ⟨v, hv, ev⟩ := k
        rcases Q.FX t ht v hv ev.symm with ⟨k, -⟩ | ⟨k, -⟩
        · have e3 : F t = z.P.run 0 := by rw [k, Q.F0, Q.P0]
          exact absurd (Q.iP i0 i1 (e3.symm.trans (hP ⟨0, i0, e3.symm⟩))) zero_ne_one
        · exact absurd (le_antisymm ht₂.2 (k ▸ h12)) t21
      · rw [hP k]
        have e4 : z.P.run 1 = z.m.finish := by rw [(P_eq h hi).2, ← Q.H0]; unfold lne; rw [mul_zero, lin_zero]; rfl
        rw [e4]
        exact .inr ⟨1, i1, rfl⟩
    cases hz : z.μ with
    | idle => exact absurd hz hi
    | launch =>
      obtain ⟨l1, l2, l3, -⟩ := h.launch hz
      have e4 : z.P.run 1 = z.m.finish := by rw [(P_eq h hi).2, ← Q.H0]; unfold lne; rw [mul_zero, lin_zero]; rfl
      obtain ⟨q₀, hq₀, e₀⟩ : z.m.finish ∈ F '' I := hFi ▸ l2
      obtain ⟨t, ht, e, hP⟩ := Q.f₃ hq₀ (e4.trans e₀.symm) r1
      exact fin q₀ hq₀ t ⟨hq₀.1.trans ht.1, ht.2⟩ ht.1 e (fun _ k => l3 (.inl (e₀ ▸ k))) fun k => e ▸ hP (e ▸ k)
    | fresh =>
      have hB := (h.fresh hz).1
      have a0' : Act 0 z := fun _ => hz
      obtain ⟨c₀, d₀, hc₀, hd₀, kc, kd, rc, rd, gc, gd, s1, -, le0⟩ := ft 0 a0'
      have cd := s1 rfl
      have kc' : lne z σ c₀ ∈ wal Φ z.y \ z.P.trace := by simpa [bk₁] using kc
      have kd' : lne z σ d₀ ∈ z.P.trace := recP_sub h hi (.inl (by simpa [bk₂, hB] using kd))
      have c0 : c₀ < 0 := neg_w hc₀ 0 a0' gc kc'
      have d0 : d₀ < 0 := by
        by_contra k
        exact absurd cd (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg c0.le (not_lt.1 k)))
      have cI := abs_lt.1 hc₀
      have dI := abs_lt.1 hd₀
      have d1 : -d₀ ∈ I := ⟨by linarith, by linarith⟩
      have c1 : -c₀ ∈ I := ⟨by linarith, by linarith⟩
      obtain ⟨p, hp, ep⟩ := kd'
      have out := le0
      unfold Leaves at out
      rw [ite_eq_right (show ¬farOf 0 = true by simp [farOf])] at out
      rcases le_or_gt d₀ r with k | k
      · obtain ⟨p', hp', e⟩ := Q.f₁ r1 d1 (by linarith) hp (by rw [neg_neg]; exact ep.symm)
        rw [neg_neg] at e
        rw [e]
        exact path_recs G T.base₀ h hi Q hXi hp hp'.1 hp'.2 (ep ▸ rd) fun hB' => absurd hB hB'
      · have cr : r ≤ c₀ := by
          by_contra k'
          exact out (.inl ⟨not_le.1 k', k⟩)
        obtain ⟨q₀, hq₀, e₀⟩ : lne z σ c₀ ∈ F '' I := hFi ▸ kc'.1
        obtain ⟨t, ht, e, hn⟩ := Q.f₂ c1 r1 (by linarith) hq₀ (by rw [neg_neg]; exact e₀.symm) (by rw [neg_neg]; exact kc'.2)
        exact fin q₀ hq₀ t ⟨hq₀.1.trans ht.1, ht.2⟩ ht.1 e (fun hB' => absurd hB hB') fun k => absurd (e ▸ k) hn
where
  open_sub (c : Curve) : c.openTrace ⊆ c.trace := image_mono Ioo_subset_Icc_self

/-- **`EdgeStep`.** -/
theorem edgeStep {i : Bool} {k : ℝ} {p : Profile} (hk : ordinary k) (hp : p.valid) (h1 : p.one = none) : EdgeStep N11_4Gek.AdmUsedK i k p := by
  filter_upwards with L A hA J₀ J₁ B₀ B₁ s N₀ b₀ N B δ H hB hδ
  have hv : ∀ e, (A e).valid p e L := hA.1.1.redraw.1
  have sh : ∀ {e : End} {J : Junction}, Strand.Based p L A e J → ∃ M, e.wallValue (p.wall s) ≠ 0 → N11_4Sdj.Short J s M := fun {e J} B => by
    by_cases h : e.wallValue (p.wall s) = 0
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨M, hM⟩ := N11_4Sdj.shortStep J B.ok s (by rw [B.at_, B.prof]; exact h)
      exact ⟨M, fun _ => hM⟩
  obtain ⟨M₀, m₀⟩ := sh B₀
  obtain ⟨M₁, m₁⟩ := sh B₁
  refine ⟨80 * L + |M₀| + |M₁|, fun C D D₀ D₁ => ?_⟩
  intro Φ ok
  have P : N11_4Sdj.Place Φ := N11_4Sdj.place_of (Φ := Φ) hv B₀ B₁ m₀ m₁ le_rfl ok
  have L0 : 0 < L := P.geo.pos
  have big : 40 * L < D := by
    have h2 : 80 * L + |M₀| + |M₁| ≤ D := ok.deep
    linarith [abs_nonneg M₀, abs_nonneg M₁]
  refine edgeAt (Dm := 80 * L + |M₀| + |M₁|) ⟨hk, hp, h1, P.geo, big, B₀, B₁, ok⟩ N₀ b₀ N B δ H fun z hz hG => ?_
  rw [hz.goal] at hG
  have hsub : z.P.trace ⊆ (way z.u z.m).trace := IGBlueprint.R11w.Rdm.through_sub _ _
  exact N11_4Ssa.aim P.geo B₀ hz (hsub hG)

end IGBlueprint.Lib.N11_4Sqf
