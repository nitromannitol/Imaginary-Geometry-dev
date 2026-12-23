import IGBlueprint.Lib.N72_4FinWal
import IGBlueprint.Lib.N72_4FinMaf
import IGBlueprint.Lib.N72_4FinCtc
import IGBlueprint.Lib.N72_4FinSen

/-!
# Node 72.4, `SeenStep`: a contact in the disk from a contact in the plane

`det_seen`: at a collision (`Cy`) each true visit of a wall with a positive gap comes from a contact of two lifted lines of the plane, so it is seen by a gate
pair. The input `Ctp` is `contact_box`, the input `Frd` is `field_read`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (sheetWin sheetAt)
open IGBlueprint.Lib.N27_5Fin (GoodLine)
open IGBlueprint.Lib.N72_3Fin.Cfg

/-- The contacts of the lifted lines are seen by gate pairs. -/
def Ctp (pp : Seed) (T : GatePair → Set HField) (h : PlaneField) (a b : Passage) (gp : Side → ℕ → ℝ) : Prop :=
  ∀ σ : Side, ∀ j : ℕ, 1 ≤ j → 0 < gp σ j → ∀ s t : ℝ, (σ.select b a).pos s = deck j (a.pos t) → ∃ (bN : Fin 2 × ℤ) (B A : Passage),
    (∀ r, B.pos r = Complex.exp (a.pos r)) ∧ (∀ r, A.pos r = Complex.exp ((σ.select b a).pos r)) ∧
      ∀ δ > 0, Seen pp.q T ((sheetAt bN.1 bN.2).field (sheetWin bN.1) pp h) B A t s (gp σ j) δ

/-- The field of the disk is the field of the plane in the logarithm. -/
def Frd (p : ConeProfile) (pp : Seed) (h : PlaneField) (Φ : ℂ → ℂ) (θ : ℝ) (g : DiskField) : Prop :=
  ∀ V : Window, points V ⊆ H → InjOn (crc θ) (points V) → IsPreconnected (points V) → ∃ α₀ : ℂ → ℝ, Lift (points V) Φ α₀ ∧ ∀ s : Side, ∃ c : ℝ,
    dfl p θ g s V = shift (pullAdd V (fun z => Complex.exp (Φ z)) (fun z => -chi pp.q * α₀ z - (chi pp.q + pp.A) * (Φ z).im - pp.b * (Φ z).re) h) c

theorem hb_conn (x r : ℝ) : IsPreconnected (points (hb x r)) := by
  have : points (hb x r) = H ∩ ball (x : ℂ) r := by
    ext z; rw [mem_hb, mem_inter_iff, mem_ball, dist_eq_norm]; exact Iff.rfl
  rw [this]
  exact ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected

variable {e : Prop} {a b : Passage} {T' : Set Lens} {d : InwardLift} {s₀ : ℝ} {E : ℂ → ℂ} {Y : ℝ → ℂ} {x₀ y₀ y₁ t₁ q : ℝ}

theorem det_seen (h : Cy e a b T' d s₀ E Y x₀ y₀ y₁ t₁ q) {p : ConeProfile} {pp : Seed} {T : GatePair → Set HField} {f : PlaneField} {gp : Side → ℕ → ℝ} {θ : ℝ}
    {g : DiskField} (hc : Ctp pp T f a b gp) (hf : Frd p pp f (fun z => E (tn z)) θ g) (σ : Side) (j : ℕ) (hj : 1 ≤ j) (hgp : 0 < gp σ j) {t : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) {x : ℝ} (hx : x ∈ Ioo ((j : ℝ) - 1) (j + q)) (hr : (Zb a b E x₀ y₁ q σ).run t = realPt x) :
    gp σ j < 2 * lam pp.q - π * chi pp.q ∧ ∀ ε > 0, ∃ g' G r c φ α m n ρ τ, r < ε ∧ g'.ordered pp.q .right ∧ g'.height pp.q = gp σ j ∧ G ∈ T g' ∧ GoodLine (g'.first pp.q G) g'.x ∧
      Match pp.q g' G x r (shift (dfl p θ g σ _) c) (Zb a b E x₀ y₁ q σ) t φ α m n ρ τ := by
  obtain ⟨ω, w1, w2, w3⟩ := wall_near h σ
  obtain ⟨v, v1, v2, v3⟩ := bank_a h
  have hbk : ∀ y ∈ Ioo ((j:ℝ) - 1) (j + q), E (ax y) = deck j (a.pos (v (y - j))) := fun y hy => by
    have := bank_deck h v3 (j := (j : ℤ)) (x := y) (by push_cast; exact hy)
    push_cast at this; exact this
  -- the contact
  obtain ⟨-, z₀, hz₀, e1, e2⟩ := w3 t ht
  have e3 : z₀ = x := (OnePoint.coe_injective (hr.symm.trans e1)).symm
  rw [e3, tn_real, hbk x hx] at e2
  obtain ⟨bN, B, A, hB, hA, hs⟩ := hc σ j hj hgp (ω t) (v (x - j)) e2.symm
  refine ⟨(hs 1 one_pos).1, fun ε hε => ?_⟩
  obtain ⟨-, g', G, C, u₀, u₁, m₀, m₁, τ, ς, a1, a2, a3, a4, -, a6, a7, -, a9, a10, -, -, a13, a14, -, R₁, R₂⟩ := hs 1 one_pos
  -- the data of the map
  have hE : ContinuousOn (fun z => E (tn z)) {z : ℂ | 0 ≤ z.im} := h.cE.comp (by unfold tn; fun_prop) fun z hz => by
    show (tn z).re ≤ 0
    rw [tn_re]; exact neg_nonpos.2 (mul_nonneg ft_pos.le hz)
  have hHl : ∀ z : ℂ, 0 < z.im → tn z ∈ Hl := fun z hz => by
    show (tn z).re < 0
    rw [tn_re]; exact neg_neg_of_pos (mul_pos ft_pos hz)
  have hd : DifferentiableOn ℂ (fun z => E (tn z)) H := h.hol.comp (by unfold tn; fun_prop) fun z hz => hHl z hz
  have htn : ∀ z w : ℂ, tn z = tn w → z = w := fun z w e => mul_right_cancel₀ ci_ne e
  set R := min (x - (j - 1)) (min (j + q - x) (1/2)) with hRd
  have hR : 0 < R := lt_min (by linarith [hx.1]) (lt_min (by linarith [hx.2]) (by norm_num))
  have hR1 : R ≤ x - (j - 1) := min_le_left _ _
  have hR2 : R ≤ j + q - x := (min_le_right _ _).trans (min_le_left _ _)
  have hR3 : R ≤ 1/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hI : ∀ y ∈ Ioo (x - R) (x + R), y ∈ Ioo ((j:ℝ) - 1) (j + q) := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hI' : ∀ y ∈ Ioo (x - R) (x + R), y - j ∈ Ioo (-1 : ℝ) q := fun y hy => ⟨by linarith [(hI y hy).1], by linarith [(hI y hy).2]⟩
  have hinj : InjOn (fun z => E (tn z)) (hbc x R) := by
    intro z hz w hw hzw
    have hre : ∀ {z : ℂ}, z ∈ hbc x R → z.im = 0 → ∃ y ∈ Ioo (x - R) (x + R), z = (y : ℂ) := fun {z} hz h0 => by
      have h1 : z = (z.re : ℂ) := Complex.ext rfl (by simp [h0])
      refine ⟨z.re, ?_, h1⟩
      have h2 := hz.2
      rw [h1, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at h2
      constructor <;> linarith [h2.1, h2.2]
    have hle : ∀ {z : ℂ}, z ∈ hbc x R → (tn z).re ≤ 0 := fun {z} hz => by rw [tn_re]; exact neg_nonpos.2 (mul_nonneg ft_pos.le hz.1)
    rcases hz.1.eq_or_lt with h1 | h1
    · rcases hw.1.eq_or_lt with h2 | h2
      · obtain ⟨y, hy, rfl⟩ := hre hz h1.symm
        obtain ⟨y', hy', rfl⟩ := hre hw h2.symm
        simp only [tn_real] at hzw
        rw [hbk y (hI y hy), hbk y' (hI y' hy')] at hzw
        have h3 := v2.injOn (hI' y hy) (hI' y' hy') (h.la.inj (deck_inj _ hzw))
        have h4 : y = y' := by linarith
        rw [h4]
      · exact (htn _ _ (h.inj _ (hHl w h2) _ (hle hz) hzw.symm)).symm
    · exact htn _ _ (h.inj _ (hHl z h1) _ (hle hw) hzw)
  have hnt : Icc (t - min t (1 - t) / 2) (t + min t (1 - t) / 2) ⊆ Ioo 0 1 := fun u hu => by
    have h1 := min_le_left t (1 - t); have h2 := min_le_right t (1 - t)
    constructor <;> linarith [hu.1, hu.2, ht.1, ht.2]
  have hexp : ∀ (n : ℤ) (z : ℂ), Complex.exp (deck n z) = Complex.exp z := fun n z => by
    unfold deck; rw [Complex.exp_add]
    have : Complex.exp ((fullTurn * n : ℝ) * Complex.I) = 1 := Complex.exp_eq_one_iff.2 ⟨n, by unfold fullTurn; push_cast; ring⟩
    first
      | rw [this, mul_one]
      | (push_cast at this ⊢; rw [this, mul_one])
  obtain ⟨r, φ, r1, r2, M, m1, m2⟩ := match_geo (Φ := fun z => E (tn z)) (v := fun y => v (y - j)) (W := Zb a b E x₀ y₁ q σ) (ω := ω) a6 R₁ R₂ (tb := v (x - j)) (sb := ω t) ⟨a9, a10⟩ ⟨a13, a14⟩ hR (hE.mono fun z hz => hz.1)
    (hd.mono fun z hz => (mem_hb.1 hz).1) hinj (v1.comp (by fun_prop) hI') (fun y hy y' hy' hyy => v2 (hI' y hy) (hI' y' hy') (by linarith)) rfl
    (fun y hy => by simp only [tn_real]; rw [hbk y (hI y hy), hexp, hB]) (by rw [hA, hB, e2.symm, hexp]) ht hr (half_pos (lt_min ht.1 (by linarith [ht.2]))) hnt (w1.mono hnt) (w2.mono hnt) rfl
    (fun u hu => by obtain ⟨-, z, hz, k1, k2⟩ := w3 u (hnt hu); exact ⟨z, hz, k1, by rw [k2, hA]⟩) hε
  have hcr : InjOn (crc θ) (points (hb x r)) := (crc_inj_ball θ x).mono fun z hz => by
    rw [mem_ball, dist_eq_norm]; exact (mem_hb.1 hz).2.trans_le (r2.trans hR3)
  obtain ⟨α₀, l1, l2⟩ := hf (hb x r) (fun z hz => (mem_hb.1 hz).1) hcr (hb_conn x r)
  obtain ⟨c₁, l2⟩ := l2 σ
  obtain ⟨α, c₂, l3, l4⟩ := match_field le_top f (N29_1.sheetAt_over bN.1 bN.2) rfl a6 a7 (hb_conn x r) (hd.mono fun z hz => (mem_hb.1 hz).1) l1 M.diff
    (M.inj.mono hb_hbc) (m1.mono_left hb_hbc) (fun z hz => m2 z (hb_hbc hz)) (g'.β * chi pp.q)
  refine ⟨g', G, r, c₂ - c₁, φ, α, _, _, _, _, r1, a1, a2, a3, a4, ⟨M.pos, M.cont, M.inj, M.diff, M.maps, l3, ?_, M.con, M.at_, M.bank, M.time, M.wall⟩⟩
  rw [l2, N25_2Pin.shift_shift, add_sub_cancel]
  exact l4

end IGBlueprint.Lib.N72_4Fin
