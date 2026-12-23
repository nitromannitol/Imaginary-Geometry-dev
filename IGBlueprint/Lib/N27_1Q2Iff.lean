import IGBlueprint.Lib.N27_1Q2Rat
import IGBlueprint.Lib.N27_5FinGap
import IGBlueprint.Lib.N28_2FinRay

/-!
# Node 27.1, piece Q2: a trial read from the readings of two passages

`Rd a z L p A`: the live times, positions and secant arguments of the passage `a`, which starts at `z`, are
read by `L`, `p`, `A`. `trial_iff`: a trial is the existence of two times and of one point of the Polish
space `Par` for which the condition `TrialB` holds; `TrialB` uses the readings at rational times only.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_1Q2

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (IsPath localArc_cont)

structure Rd (a : Passage) (z : ℂ) (L : Set ℝ) (p : ℝ → ℂ) (A : ℝ × ℝ → ℝ) : Prop where
  path : IsPath a
  low : ∀ t ∈ a.I, Iic t ⊆ a.I
  bot : Tendsto a.pos atBot (𝓝 z)
  start : ∀ t ∈ a.I, a.earlier t ⊆ insert z (a.pos '' Iic t)
  eL : ∀ t, t ∈ L ↔ t ∈ a.I
  ep : ∀ t ∈ a.I, p t = a.pos t
  eA : ∀ t ∈ a.I, ∀ s < t, A (s, t) = a.arg s t

/-! ### The conditions at rational times -/

def IsoB (p : ℝ → ℂ) (T s : ℝ) : Prop :=
  ∀ n, ∃ m, ∀ r : ℚ, (r : ℝ) < T → sc n < |(r : ℝ) - s| → sc m ≤ ‖p r - p s‖

def DisjB (pa pb : ℝ → ℂ) (q t : ℝ) : Prop :=
  ∀ n : ℕ, ∃ m, ∀ r r' : ℚ, t - n < r → (r : ℝ) < t - sc n → q - n < r' → (r' : ℝ) < q → sc m ≤ ‖pb r - pa r'‖

def PastB (O : Set ℂ) (p : ℝ → ℂ) (t : ℝ) : Prop := ∃ m, ∀ r : ℚ, (r : ℝ) < t → p r ∈ core O m

def StrB (g : ℝ → ℂ) (s : ℝ) : Prop :=
  ∃ n, (∀ r : ℚ, s - sc n < r → (r : ℝ) < s + sc n → (g r).im = 0) ∧
    ∀ r r' : ℚ, s - sc n < r → r < r' → (r' : ℝ) < s + sc n → (g r).re < (g r').re

/-- the frozen `signed` with height difference zero -/
def SignB (k : ℝ) (e : Side) (c₀ : ℝ) (pa pb : ℝ → ℂ) (Aa Ab : ℝ × ℝ → ℝ) (s t : ℝ) (y : Par) : Prop :=
  (y.1.1 (pa s) = 0 ∧ StrB (fun u => y.1.1 (pa u)) s) ∧
  ((∃ n, ∀ r : ℚ, t - sc n < r → (r : ℝ) < t → 0 ≤ -e.sign * (y.1.1 (pb r)).im) ∧
    ∀ n, ∃ r : ℚ, t - sc n < r ∧ (r : ℝ) < t ∧ 0 < -e.sign * (y.1.1 (pb r)).im) ∧
  ∃ m n : ℤ, ((∃ N, ∀ r : ℚ, s < r → (r : ℝ) < s + sc N → Aa (s, r) + lv y.2 (pa s) (pa r) = fullTurn * m) ∧
    ∃ N, ∀ r : ℚ, t - sc N < r → (r : ℝ) < t →
      Ab (r, t) + lv y.2 (pb r) (pb t) - Flattening.halfArg e (-y.1.1 (pb r)) = fullTurn * n) ∧
    0 = c₀ + ((n - m : ℤ) : ℝ) * period k

/-- a trial, read at rational times -/
def TrialB (k : ℝ) (e : Side) (q : ℝ) (O : Set ℂ) (c₀ : ℝ) (La Lb : Set ℝ) (pa pb : ℝ → ℂ) (Aa Ab : ℝ × ℝ → ℝ)
    (s t : ℝ) (y : Par) : Prop :=
  (q ∈ La ∧ t ∈ Lb ∧ s < q) ∧ IsoB pa q s ∧ IsoB pb t t ∧ pa s = pb t ∧ DisjB pa pb q t ∧ PastB O pb t ∧
    y ∈ flat ∧ SignB k e c₀ pa pb Aa Ab s t y

/-! ### One passage -/

section One

variable {a : Passage} {z : ℂ} {L : Set ℝ} {p : ℝ → ℂ} {A : ℝ × ℝ → ℝ} {s t T : ℝ}

theorem Rd.cont (h : Rd a z L p A) (ht : t ∈ a.I) : ContinuousOn a.pos (Iic t) :=
  h.path.cont.mono (h.low t ht)

theorem Rd.inter (h : Rd a z L p A) (ht : t ∈ a.I) : a.I ∩ Iic t = Iic t := inter_eq_right.2 (h.low t ht)

theorem Rd.iso (h : Rd a z L p A) (hT : T ∈ a.I) (hs : s ≤ T) :
    a.isolatedIn (a.I ∩ Iic T) s ↔ IsoB p T s := by
  have hsI := h.low T hT hs
  have h1 : a.isolatedIn (a.I ∩ Iic T) s ↔ ∀ N ∈ 𝓝 s, a.pos s ∉ closure (a.pos '' (Iic T \ N)) := by
    unfold Passage.isolatedIn
    rw [h.inter hT]
    exact ⟨fun h => h.2.2, fun h2 => ⟨h.path.arc s hsI, hs, h2⟩⟩
  rw [h1, iso_rat (h.cont hT)]
  unfold IsoB
  refine forall_congr' fun n => exists_congr fun m => forall_congr' fun r => forall_congr' fun hr => ?_
  rw [h.ep _ (h.low T hT hr.le), h.ep s hsI]

theorem Rd.past (h : Rd a z L p A) (ht : t ∈ a.I) {O : Set ℂ} (hO : IsOpen O) : a.earlier t ⊆ O ↔ PastB O p t := by
  unfold Passage.earlier PastB
  rw [h.inter ht, past_rat hO h.bot (h.cont ht)]
  refine exists_congr fun m => forall_congr' fun r => forall_congr' fun hr => ?_
  rw [h.ep _ (h.low t ht hr.le)]

/-- Shortly before a live time the passage is not at a given point. -/
theorem Rd.off (h : Rd a z L p A) (ht : t ∈ a.I) (w : ℂ) :
    ∀ᶠ u in 𝓝[<] t, a.pos u ≠ w := by
  obtain ⟨d, hd, -, -, hi, -⟩ := h.path.arc t ht
  by_cases h1 : ∃ u₀ ∈ Ioo (t - d) t, a.pos u₀ = w
  · obtain ⟨u₀, hu₀, h2⟩ := h1
    filter_upwards [Ioo_mem_nhdsLT hu₀.2] with u hu h3
    exact hu.1.ne (hi ⟨hu₀.1.le, by linarith [hu₀.2]⟩ ⟨by linarith [hu.1, hu₀.1], by linarith [hu.2]⟩ (h2.trans h3.symm))
  · push Not at h1
    filter_upwards [Ioo_mem_nhdsLT (show t - d < t by linarith)] with u hu
    exact h1 u hu

end One

/-! ### The signed contact -/

section Two

variable {a b : Passage} {za zb : ℂ} {La Lb : Set ℝ} {pa pb : ℝ → ℂ} {Aa Ab : ℝ × ℝ → ℝ} {k q s t : ℝ} {e : Side}

theorem lv_contOn {y : Par} (hy : y ∈ flat) : ContinuousOn (fun p : ℂ × ℂ => lv y.2 p.1 p.2) {p | p.1 ≠ p.2} :=
  (toF_lift y hy).1.mono fun _ hp => ⟨trivial, trivial, hp⟩

theorem sign_iff (ha : Rd a za La pa Aa) (hb : Rd b zb Lb pb Ab) (hs : s ∈ a.I) (ht : t ∈ b.I)
    (hst : a.pos s = b.pos t) (y : Par) (hy : y ∈ flat) :
    ((toF y hy).straight a s ∧ (toF y hy).fromSide e b t ∧ (toF y hy).gap e a b k s t 0) ↔
      SignB k e (b.offset - a.offset) pa pb Aa Ab s t y := by
  have hFc : Continuous y.1.1 := y.1.1.continuous
  have hF : ∀ z, (toF y hy).F z = y.1.1 z := fun _ => rfl
  have hLv : ∀ z w, (toF y hy).L z w = lv y.2 z w := fun _ _ => rfl
  obtain ⟨d, hd, hdI, hdc, hdi, hda⟩ := ha.path.arc s hs
  obtain ⟨d', hd', hdI', hdc', hdi', hda'⟩ := hb.path.arc t ht
  have psa := ha.ep s hs
  have ptb := hb.ep t ht
  -- the straight arc
  have h1 : (toF y hy).straight a s ↔ y.1.1 (pa s) = 0 ∧ StrB (fun u => y.1.1 (pa u)) s := by
    have hE : EqOn pa a.pos (Ioo (s - d) (s + d)) := fun u hu => ha.ep u (hdI (Ioo_subset_Icc_self hu))
    unfold StrB
    rw [← straight_rat (g := fun u => y.1.1 (pa u)) ⟨d, hd, hFc.comp_continuousOn
      ((hdc.mono Ioo_subset_Icc_self).congr hE)⟩, psa]
    have hnb : Ioo (s - d) (s + d) ∈ 𝓝 s := Ioo_mem_nhds (by linarith) (by linarith)
    constructor
    · rintro ⟨-, h2, N, hN, h3, h4⟩
      refine ⟨h2, N ∩ Ioo (s - d) (s + d), inter_mem hN hnb, fun u hu v hv huv => ?_, fun u hu => ?_⟩
      · show (y.1.1 (pa u)).re < (y.1.1 (pa v)).re
        rw [hE hu.2, hE hv.2]; exact h3 hu.1 hv.1 huv
      · show (y.1.1 (pa u)).im = 0
        rw [hE hu.2]; exact h4 u hu.1
    · rintro ⟨h2, N, hN, h3, h4⟩
      refine ⟨toF_lift y hy, h2, N ∩ Ioo (s - d) (s + d), inter_mem hN hnb, fun u hu v hv huv => ?_, fun u hu => ?_⟩
      · have : (y.1.1 (pa u)).re < (y.1.1 (pa v)).re := h3 hu.1 hv.1 huv
        rwa [hE hu.2, hE hv.2] at this
      · have : (y.1.1 (pa u)).im = 0 := h4 u hu.1
        rwa [hE hu.2] at this
  -- the side of arrival
  have hbl : ∀ u < t, u ∈ b.I := fun u hu => hb.low t ht hu.le
  have hpb : ∀ u < t, pb u = b.pos u := fun u hu => hb.ep u (hbl u hu)
  have hcb : ContinuousOn pb (Iio t) := (hb.path.cont.mono fun u hu => hbl u hu).congr fun u hu => hpb u hu
  have hcF : ContinuousOn (fun u => y.1.1 (pb u)) (Iio t) := hFc.comp_continuousOn hcb
  have hch : ContinuousOn (fun u => -e.sign * (y.1.1 (pb u)).im) (Iio t) :=
    continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hcF)
  have hex : ∃ c < t, ContinuousOn (fun u => -e.sign * (y.1.1 (pb u)).im) (Ioo c t) :=
    ⟨t - 1, by linarith, hch.mono fun u hu => hu.2⟩
  have hht : ∀ u < t, (toF y hy).height e b u = -e.sign * (y.1.1 (pb u)).im := fun u hu => by
    rw [hpb u hu]; rfl
  have h2a : (∀ᶠ u in 𝓝[<] t, 0 ≤ (toF y hy).height e b u) ↔
      ∃ n, ∀ r : ℚ, t - sc n < r → (r : ℝ) < t → 0 ≤ -e.sign * (y.1.1 (pb r)).im := by
    refine Iff.trans (eventually_congr ?_) (left_ev (C := Ici (0 : ℝ)) hex isClosed_Ici)
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [hht u hu]; exact Iff.rfl
  have h2b : (∃ᶠ u in 𝓝[<] t, 0 < (toF y hy).height e b u) ↔
      ∀ n, ∃ r : ℚ, t - sc n < r ∧ (r : ℝ) < t ∧ 0 < -e.sign * (y.1.1 (pb r)).im := by
    refine Iff.trans (frequently_congr ?_) (left_fr (C := Ioi (0 : ℝ)) hex isOpen_Ioi)
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [hht u hu]; exact Iff.rfl
  -- the branch along the receiver
  have h3 : ∀ m : ℤ, (∀ᶠ u in 𝓝[>] s, (toF y hy).angle a s u = fullTurn * m) ↔
      ∃ N, ∀ r : ℚ, s < r → (r : ℝ) < s + sc N → Aa (s, r) + lv y.2 (pa s) (pa r) = fullTurn * m := by
    intro m
    have hIoo : ∀ u ∈ Ioo s (s + d), u ∈ Icc (s - d) (s + d) := fun u hu => ⟨by linarith [hu.1], hu.2.le⟩
    have heq : EqOn (fun u => Aa (s, u) + lv y.2 (pa s) (pa u)) (fun u => (toF y hy).angle a s u)
        (Ioo s (s + d)) := fun u hu => by
      have hu' := hdI (hIoo u hu)
      show Aa (s, u) + lv y.2 (pa s) (pa u) = a.arg s u + lv y.2 (a.pos s) (a.pos u)
      rw [ha.eA u hu' s hu.1, psa, ha.ep u hu']
    have hcont : ContinuousOn (fun u => (toF y hy).angle a s u) (Ioo s (s + d)) := by
      have hsm : s ∈ Icc (s - d) (s + d) := ⟨by linarith, by linarith⟩
      refine ContinuousOn.add ?_ ?_
      · exact hda.1.comp (by fun_prop : ContinuousOn (fun u : ℝ => (s, u)) _) fun u hu => ⟨hsm, hIoo u hu, hu.1⟩
      · exact (lv_contOn hy).comp (continuousOn_const.prodMk (hdc.mono hIoo)) fun u hu h0 =>
          hu.1.ne (hdi hsm (hIoo u hu) h0)
    refine Iff.trans (eventually_congr ?_) (right_ev (f := fun u => Aa (s, u) + lv y.2 (pa s) (pa u))
      (C := {fullTurn * (m : ℝ)}) ⟨s + d, by linarith, hcont.congr heq⟩ isClosed_singleton)
    filter_upwards [Ioo_mem_nhdsGT (show s < s + d by linarith)] with u hu
    have h5 := heq hu
    dsimp only at h5
    rw [h5]; exact Iff.rfl
  -- the branch along the incoming passage
  have h4 : y.1.1 (pa s) = 0 → (∀ᶠ u in 𝓝[<] t, 0 ≤ (toF y hy).height e b u) → ∀ n : ℤ,
      ((∀ᶠ u in 𝓝[<] t, (toF y hy).angle b u t =
          Flattening.halfArg e (-(toF y hy).F (b.pos u)) + fullTurn * n) ↔
        ∃ N, ∀ r : ℚ, t - sc N < r → (r : ℝ) < t →
          Ab (r, t) + lv y.2 (pb r) (pb t) - Flattening.halfArg e (-y.1.1 (pb r)) = fullTurn * n) := by
    intro h0 hpos n
    obtain ⟨N₀, hN₀⟩ := left_iff.1 hpos
    set c := max (t - d') (t - sc N₀) with hc
    have hct : c < t := max_lt (by linarith) (by linarith [sc_pos N₀])
    have hIoo : ∀ u ∈ Ioo c t, u ∈ Icc (t - d') (t + d') := fun u hu =>
      ⟨((le_max_left _ _).trans_lt hu.1).le, by linarith [hu.2]⟩
    have htm : t ∈ Icc (t - d') (t + d') := ⟨by linarith, by linarith⟩
    have hne : ∀ u ∈ Ioo c t, b.pos u ≠ b.pos t := fun u hu h5 => hu.2.ne (hdi' (hIoo u hu) htm h5)
    have hcp : ContinuousOn b.pos (Ioo c t) := hdc'.mono hIoo
    have heq : EqOn (fun u => Ab (u, t) + lv y.2 (pb u) (pb t) - Flattening.halfArg e (-y.1.1 (pb u)))
        (fun u => (toF y hy).angle b u t - Flattening.halfArg e (-(toF y hy).F (b.pos u))) (Ioo c t) := fun u hu => by
      show Ab (u, t) + lv y.2 (pb u) (pb t) - Flattening.halfArg e (-y.1.1 (pb u)) =
        b.arg u t + lv y.2 (b.pos u) (b.pos t) - Flattening.halfArg e (-y.1.1 (b.pos u))
      rw [hb.eA t ht u hu.2, ptb, hpb u hu.2]
    have hcont : ContinuousOn (fun u => (toF y hy).angle b u t -
        Flattening.halfArg e (-(toF y hy).F (b.pos u))) (Ioo c t) := by
      refine ContinuousOn.sub (ContinuousOn.add ?_ ?_) ?_
      · exact hda'.1.comp (by fun_prop : ContinuousOn (fun u : ℝ => (u, t)) _) fun u hu => ⟨hIoo u hu, htm, hu.2⟩
      · exact (lv_contOn hy).comp (hcp.prodMk continuousOn_const) fun u hu => hne u hu
      · refine (N27_5Fin.halfArg_contOn e).comp ((hFc.comp_continuousOn hcp).neg) fun u hu => ⟨?_, ?_⟩
        · have h5 : 0 ≤ -e.sign * (y.1.1 (b.pos u)).im := hN₀ u ((le_max_right _ _).trans_lt hu.1) hu.2
          show 0 ≤ e.sign * (-y.1.1 (b.pos u)).im
          rw [Complex.neg_im]; linarith
        · intro h5
          have h6 : y.1.1 (b.pos u) = 0 := neg_eq_zero.1 h5
          refine hne u hu ((toF y hy).F.injective ?_)
          rw [hF, hF, h6, ← hst, ← psa, h0]
    refine Iff.trans (eventually_congr ?_)
      (left_ev (f := fun u => Ab (u, t) + lv y.2 (pb u) (pb t) - Flattening.halfArg e (-y.1.1 (pb u)))
        (C := {fullTurn * (n : ℝ)}) ⟨c, hct, hcont.congr heq⟩ isClosed_singleton)
    filter_upwards [Ioo_mem_nhdsLT hct] with u hu
    have h5 := heq hu
    dsimp only at h5
    rw [h5, mem_singleton_iff, sub_eq_iff_eq_add, add_comm (fullTurn * (n : ℝ))]
  unfold SignB
  constructor
  · rintro ⟨h5, h6, m, n, ⟨h7, h8⟩, h9⟩
    have h10 := h1.1 h5
    exact ⟨h10, ⟨h2a.1 h6.1, h2b.1 h6.2⟩, m, n, ⟨(h3 m).1 h7, (h4 h10.1 h6.1 n).1 h8⟩, h9⟩
  · rintro ⟨h5, ⟨h6, h6'⟩, m, n, ⟨h7, h8⟩, h9⟩
    have h10 := h2a.2 h6
    exact ⟨h1.2 h5, ⟨h10, h2b.2 h6'⟩, m, n, ⟨(h3 m).2 h7, (h4 h5.1 h10 n).2 h8⟩, h9⟩

theorem signed_iff (ha : Rd a za La pa Aa) (hb : Rd b zb Lb pb Ab) (hs : s ∈ a.I) (ht : t ∈ b.I)
    (hst : a.pos s = b.pos t) : a.signed b k s t e 0 ↔
      ∃ y ∈ flat, SignB k e (b.offset - a.offset) pa pb Aa Ab s t y := by
  have hp : a.pairedAt b s t := ⟨ha.path.arc s hs, hb.path.arc t ht, hst⟩
  constructor
  · rintro ⟨-, f, h1, h2, h3⟩
    obtain ⟨y, hy, h4, -⟩ := ofF f h1.1
    have h5 : (toF y hy).F = f.F := Homeomorph.ext h4
    have h1' : (toF y hy).straight a s := ⟨toF_lift y hy, by rw [h5]; exact h1.2⟩
    have h2' : (toF y hy).fromSide e b t := by
      unfold Flattening.fromSide Flattening.height
      rw [h5]; exact h2
    exact ⟨y, hy, (sign_iff ha hb hs ht hst y hy).1 ⟨h1', h2', N27_5Fin.gap_congr h1 h1' hp h2 h3⟩⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨hp, toF y hy, (sign_iff ha hb hs ht hst y hy).2 h⟩

/-- **A trial is read at rational times**, with two times and one flattening as parameters. -/
theorem trial_iff (ha : Rd a za La pa Aa) (hb : Rd b zb Lb pb Ab) {O : Set ℂ} (hO : IsOpen O) :
    a.trial b k e q O ↔
      ∃ y : (ℝ × ℝ) × Par, TrialB k e q O (b.offset - a.offset) La Lb pa pb Aa Ab y.1.1 y.1.2 y.2 := by
  have hdis : ∀ {t}, q ∈ a.I → t ∈ b.I →
      (Disjoint (b.pos '' (b.I ∩ Iio t)) (a.pos '' (a.I ∩ Iic q)) ↔ DisjB pa pb q t) := by
    intro t hq ht
    have h1 : b.I ∩ Iio t = Iio t := inter_eq_right.2 fun u hu => hb.low t ht (show u ≤ t from le_of_lt hu)
    rw [ha.inter hq, h1, disj_rat (ha.cont hq) (hb.cont ht)]
    unfold DisjB
    refine forall_congr' fun n => exists_congr fun m => forall_congr' fun r => forall_congr' fun r' =>
      forall_congr' fun _ => forall_congr' fun hr => forall_congr' fun _ => forall_congr' fun hr' => ?_
    rw [ha.ep _ (ha.low q hq hr'.le), hb.ep _ (hb.low t ht (show (r : ℝ) ≤ t by linarith [sc_pos n]))]
  constructor
  · rintro ⟨s, t, ⟨h1, h2, h3, h4, h5, h6⟩, h7, h8, -⟩
    have ht : t ∈ b.I := h4.2.1.1
    have hs : s ∈ a.I := ha.low q h1 h2.le
    obtain ⟨y, hy, h9⟩ := (signed_iff ha hb hs ht h5).1 h8
    exact ⟨((s, t), y), ⟨(ha.eL q).2 h1, (hb.eL t).2 ht, h2⟩, (ha.iso h1 h2.le).1 h3, (hb.iso ht le_rfl).1 h4,
      by rw [ha.ep s hs, hb.ep t ht]; exact h5, (hdis h1 ht).1 h6, (hb.past ht hO).1 h7, hy, h9⟩
  · rintro ⟨⟨⟨s, t⟩, y⟩, ⟨h1, h1', h2⟩, h3, h4, h5, h6, h7, hy, h9⟩
    have hq : q ∈ a.I := (ha.eL q).1 h1
    have ht : t ∈ b.I := (hb.eL t).1 h1'
    have hs : s ∈ a.I := ha.low q hq (le_of_lt h2)
    have h5' : a.pos s = b.pos t := by rw [← ha.ep s hs, ← hb.ep t ht]; exact h5
    have h6' := (hdis hq ht).2 h6
    refine ⟨s, t, ⟨hq, h2, (ha.iso hq (le_of_lt h2)).2 h3, (hb.iso ht le_rfl).2 h4, h5', h6'⟩, (hb.past ht hO).2 h7,
      (signed_iff ha hb hs ht h5').2 ⟨y, hy, h9⟩, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hb.off ht za] with u hu hu' he
    have hu : u < t := hu
    rcases ha.start q hq he with h8 | ⟨v, hv, h8⟩
    · exact hu' h8
    · exact disjoint_left.1 h6' ⟨u, ⟨hb.low t ht hu.le, hu⟩, rfl⟩ ⟨v, ⟨ha.low q hq hv, hv⟩, h8⟩

end Two

end IGBlueprint.Lib.N27_1Q2
