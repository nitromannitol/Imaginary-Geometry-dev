import IGBlueprint.Lib.N50_2FinTme
import IGBlueprint.Lib.N66_3FinUsdOrd
import IGBlueprint.Lib.N57_2FinOcc

/-!
# Node 63.5: a relation which gives the occupied cover

`RelC x P`: conditions on the parameterized path `x` and the two parameterized banks `P`, each closed or Borel or analytic. `occ_of`: if the path `X` and the pair
`Z` have the relation then `Z` occupies the cover of `X`. With `N50_2Fin.pairs_of` for the other direction, the set of the paths which have banks is analytic, so the
proper shape holds also for a random target which is independent of the field.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology TopologicalSpace
open scoped Real Classical

namespace IGBlueprint.Lib.N63_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N50_2Fin (Khf cvD Edg mapG mapG_eq mapG_inj rlK ifK ChtG OkE RelB Ot rgs mem_rgs dskE reg_eq rgs_closed trace_rep)
open IGBlueprint.Lib.N47_2Fin (first_run run_mem front_cases contact_on contact_of edge_free edge_times prec_iff disk_closed front_rim)
open IGBlueprint.Lib.N60_4Fin (Bk ft ft_mem)
open IGBlueprint.Lib.N64_5Fin (Weak)
open IGBlueprint.Lib.N66_3Fin (Once)

attribute [local instance] CurveBorel.sph_secondCountable

local notation "I" => unitInterval

/-- **The relation.** -/
structure RelC (x : RawCurve) (P : Side → RawCurve) : Prop where
  rel : RelB x P
  st : ∀ s, P s 0 = x 1
  fi : ∀ s, P s 1 = x 0
  fin : x 1 = pt 0
  inj : ∀ (s : Side) (a b : I), a ≠ b → P s a ≠ P s b
  free : ∀ (s : Side) (n m : ℕ), denseSeq I n < denseSeq I m → ∃ t, (denseSeq I n < t ∧ t < denseSeq I m) ∧ ∀ t', P s t ≠ P s.opp t'
  sub : ∀ (s : Side) (a : I), ∃ t, x t = P s a
  bk : ∀ (s : Side) (a b t : I), a < b → x t = P s a → ∃ t' ≤ t, x t' = P s b
  once : ∀ (a b t t' : I), P .left a = P .right b → x t = P .left a → x t' = P .left a → t = t'
  clo : ∀ (s : Side) (a : I), P s a ∈ closure half
  con : ∀ n : ℕ, ∃ m : ℕ, ∀ z : ℂ, z ≠ 0 → pt z ∉ Ot (range x) → ‖z‖ < 1 / ((m : ℝ) + 1) → ‖value (coverDisk Complex.I (pt z))‖ ≤ 1 / ((n : ℝ) + 1)
  injF : ∀ z z' : Sph, z ∉ Ot (range x) → z' ∉ Ot (range x) → z ∉ rgs P → z' ∉ rgs P → coverDisk Complex.I z = coverDisk Complex.I z' → z = z'
  offF : ∀ (z : Sph) (s : Side) (t : I), z ∉ Ot (range x) → z ∉ rgs P → coverDisk Complex.I z ≠ coverDisk Complex.I (P s t)
  int : ∀ s : Side, ∃ n : ℕ, ∀ t : I, 0 < t → (t : ℝ) ≤ 1 / ((n : ℝ) + 2) → P s t ∈ half
  acc : ∀ n : ℕ, ∃ t t' : I, (0 < t ∧ (t : ℝ) < 1 / ((n : ℝ) + 1)) ∧ P .left t = P .right t'

variable {X : Curve} {Z : BankPair}

/-- The chamber of the data of a disk. -/
def chm (e : Edg) : Chamber := ⟨dskE e, cvD (e.1 ifK), cvD (e.1 (rlK 0))⟩

theorem z0 (G : C(Khf, ℂ)) : mapG G (pt 0) = cvD (G (rlK 0)) := by
  rw [← mapG_eq]; show _ = mapG G (realPt 0); rw [N7_3Fin.realPt_zero]

section
variable (h : RelC X.rep (fun s => (Z s).rep))
include h

omit h in
theorem rr (c : Curve) (t : I) : c.rep t = c.run t := (N17_2Chart.run_coe c t).symm

omit h in
theorem get {c : Curve} {w : Sph} (hw : w ∈ c.trace) : ∃ t : I, c.rep t = w := by
  rw [trace_rep] at hw; exact hw

omit h in
theorem of_rep {c : Curve} (t : I) : c.rep t ∈ c.trace := by rw [trace_rep]; exact ⟨t, rfl⟩

omit h in
theorem rgs_rim : rgs (fun s => (Z s).rep) = Z.rim := by
  ext w
  simp only [rgs, mem_iUnion]
  constructor
  · rintro ⟨s, hw⟩; exact N57_2Fin.rim_of (s := s) (by rw [trace_rep]; exact hw)
  · intro hw; obtain ⟨s, hw⟩ := N57_2Fin.of_rim hw; exact ⟨s, by rw [← trace_rep]; exact hw⟩

theorem c_simple (s : Side) : (Z s).Simple := fun a ha b hb e => by
  by_contra hn
  refine h.inj s ⟨a, ha⟩ ⟨b, hb⟩ (fun e' => hn (congrArg Subtype.val e')) ?_
  show (Z s).rep _ = (Z s).rep _
  rw [rr, rr]; exact e

theorem c_bk : Bk X Z := by
  refine ⟨c_simple h, fun s => ?_⟩
  have hsub : (Z s).trace ⊆ X.trace := fun w hw => by
    obtain ⟨a, rfl⟩ := get hw
    obtain ⟨t, ht⟩ := h.sub s a
    rw [← ht]; exact of_rep t
  have key : ∀ a b : I, a < b → ft X ((Z s).run b) ≤ ft X ((Z s).run a) := fun a b hab => by
    have ha := hsub (run_mem (Z s) a.2)
    have h1 : X.rep ⟨ft X ((Z s).run a), ft_mem _ _⟩ = (Z s).rep a := by rw [rr, rr]; exact first_run ha
    obtain ⟨t', ht', e⟩ := h.bk s a b _ hab h1
    refine le_trans (N4_1.firstTime_le t'.2 ?_) ht'
    show X.run t' = (Z s).run b
    rw [← rr, ← rr]; exact e
  refine ⟨hsub, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  rw [prec_iff (c_simple h s) ha hb]
  have ha' := hsub (run_mem (Z s) ha)
  have hb' := hsub (run_mem (Z s) hb)
  constructor
  · intro hab
    refine ⟨hb', ha', ?_⟩
    rcases hab.eq_or_lt with rfl | h1
    · exact le_rfl
    · exact key ⟨a, ha⟩ ⟨b, hb⟩ h1
  · intro hp
    by_contra hn
    have h1 := key ⟨b, hb⟩ ⟨a, ha⟩ (not_le.1 hn)
    have h2 : ft X ((Z s).run a) = ft X ((Z s).run b) := le_antisymm h1 hp.2.2
    exact hn ((c_simple h s ha hb (N60_4Fin.ft_inj ha' hb' h2)).le)

variable {e : Edg} (ok : OkE X.rep (fun s => (Z s).rep) e)
include ok

omit h in
theorem ends_mem (s : Side) : (chm e).leave ∈ (Z s).trace ∧ (chm e).enter ∈ (Z s).trace := by
  refine ⟨?_, ?_⟩
  · show cvD _ ∈ _
    rw [ok.e0 s]; exact of_rep _
  · show cvD _ ∈ _
    rw [ok.e1 s]; exact of_rep _

omit h in
theorem ends_ne : (chm e).leave ≠ (chm e).enter := fun e1 => by
  have h1 : mapG e.1 (rlK 0).1 = mapG e.1 ifK.1 := by rw [mapG_eq, mapG_eq]; exact e1
  exact OnePoint.coe_ne_infty _ (mapG_inj ok.ch (rlK 0).2 ifK.2 h1)

theorem c_times (s : Side) : (e.2.2 s).1 < (e.2.2 s).2 ∧ (Z s).precedes (chm e).leave (chm e).enter := by
  have hb := c_bk h
  obtain ⟨m1, m2⟩ := ends_mem ok s
  have h1 : (Z s).precedes (chm e).leave (chm e).enter := by
    refine (hb.prec m1 m2).2 ?_
    have h3 : ft X (chm e).enter ≤ e.2.1.1 := N4_1.firstTime_le e.2.1.1.2 (by show X.run _ = _; rw [← rr]; exact ok.ent.symm)
    have h4 := ok.tim (rlK 0) ⟨ft X (chm e).leave, ft_mem _ _⟩ (by rw [rr]; exact first_run (hb.sub m1))
    exact h3.trans h4.1
  refine ⟨?_, h1⟩
  have e0 : (Z s).run (e.2.2 s).1 = (chm e).leave := by rw [← rr]; exact (ok.e0 s).symm
  have e1 : (Z s).run (e.2.2 s).2 = (chm e).enter := by rw [← rr]; exact (ok.e1 s).symm
  have h2 := h1
  rw [← e0, ← e1, prec_iff (c_simple h s) (e.2.2 s).1.2 (e.2.2 s).2.2] at h2
  exact lt_of_le_of_ne h2 fun e' => ends_ne ok (by rw [← e0, ← e1, e'])

theorem c_across (s : Side) : (Z.across (chm e) s).openTrace = (Z s).run '' Ioo ((e.2.2 s).1 : ℝ) (e.2.2 s).2 := by
  have e0 : (Z s).run (e.2.2 s).1 = (chm e).leave := by rw [← rr]; exact (ok.e0 s).symm
  have e1 : (Z s).run (e.2.2 s).2 = (chm e).enter := by rw [← rr]; exact (ok.e1 s).symm
  show ((Z s).between (chm e).leave (chm e).enter).openTrace = _
  rw [← e0, ← e1]
  exact (N15_8Fin.run_arc (c_simple h s) (e.2.2 s).1.2 (e.2.2 s).2.2 (c_times h ok s).1).2

/-- The points of an arc are images of the ray. -/
theorem c_arc (s : Side) {u : ℝ} (hu : u ∈ Ioo ((e.2.2 s).1 : ℝ) (e.2.2 s).2) : (Z s).run u ∈ mapG e.1 '' s.physicalRay := by
  have hs := c_simple h s
  have huI : u ∈ I := ⟨(e.2.2 s).1.2.1.trans hu.1.le, hu.2.le.trans (e.2.2 s).2.2.2⟩
  obtain ⟨y, hy, ey⟩ := ok.cov s ⟨u, huI⟩ hu.1.le hu.2.le
  rw [rr] at ey
  have hyf : y.1 ∈ frontier half := by rw [N1_1.isOpen_half.frontier_eq]; exact ⟨y.2, hy⟩
  rcases N17_2Far.frontier_half_cases hyf with e1 | ⟨r, e1⟩
  · have e2 : y = ifK := Subtype.ext e1
    rw [e2, ok.e1 s, rr] at ey
    exact absurd (hs (e.2.2 s).2.2 huI ey) hu.2.ne'
  · have e2 : y = rlK r := Subtype.ext e1
    rw [e2] at ey
    by_cases h0 : r = 0
    · subst h0
      rw [ok.e0 s, rr] at ey
      exact absurd (hs (e.2.2 s).1.2 huI ey) hu.1.ne
    · obtain ⟨s', hr⟩ := N9_3Fin.sign_pos_or h0
      rcases N50_2Fin.side_or s s' with rfl | rfl
      · exact ⟨realPt r, ⟨r, hr, rfl⟩, (mapG_eq e.1 (rlK r)).trans ey⟩
      · refine absurd ?_ (ok.opp s.opp r hr ⟨u, huI⟩)
        rw [N50_2Fin.oppopp, rr]; exact ey

theorem c_bank (s : Side) : bank (mapG e.1) s = (Z.across (chm e) s).openTrace := by
  rw [c_across h ok]
  have hs := c_simple h s
  refine Subset.antisymm ?_ (by rintro _ ⟨u, hu, rfl⟩; exact c_arc h ok s hu)
  obtain ⟨hlt, -⟩ := c_times h ok s
  have hlt' : ((e.2.2 s).1 : ℝ) < (e.2.2 s).2 := hlt
  set l : ℝ := ((e.2.2 s).1 : ℝ) with hl
  set r : ℝ := ((e.2.2 s).2 : ℝ) with hr
  have hlI : l ∈ I := (e.2.2 s).1.2
  have hrI : r ∈ I := (e.2.2 s).2.2
  have hray : s.physicalRay ⊆ closure half := by rintro _ ⟨x, -, rfl⟩; exact (rlK x).2
  have hp : IsPreconnected (mapG e.1 '' s.physicalRay) := by
    refine IsPreconnected.image ?_ _ ((N50_2Fin.mapG_cont e.1).mono hray)
    refine IsPreconnected.image ?_ _ (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn
    refine (show OrdConnected s.ray from ⟨fun a ha b hb c hc => ?_⟩).isPreconnected
    have ha' : 0 < s.sign * a := ha
    have hb' : 0 < s.sign * b := hb
    show 0 < s.sign * c
    cases s <;> simp only [Side.sign] at * <;> linarith [hc.1, hc.2]
  have hin : mapG e.1 '' s.physicalRay ⊆ (Z s).trace := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨t, ht⟩ := ok.ray s x hx
    rw [show mapG e.1 (realPt x) = _ from mapG_eq e.1 (rlK x), ht]; exact of_rep t
  have hm0 : (Z s).run l ∉ mapG e.1 '' s.physicalRay := by
    rintro ⟨_, ⟨x, hx, rfl⟩, h1⟩
    have h2 : mapG e.1 (rlK x).1 = mapG e.1 (rlK 0).1 := by rw [mapG_eq e.1 (rlK 0), ok.e0 s, rr]; exact h1
    have h3 : (x : ℂ) = ((0 : ℝ) : ℂ) := OnePoint.coe_injective (mapG_inj ok.ch (rlK x).2 (rlK 0).2 h2)
    have h4 : x = 0 := by exact_mod_cast h3
    rw [h4] at hx
    exact absurd (show 0 < s.sign * 0 from hx) (by simp)
  have hm1 : (Z s).run r ∉ mapG e.1 '' s.physicalRay := by
    rintro ⟨_, ⟨x, hx, rfl⟩, h1⟩
    have h2 : mapG e.1 (rlK x).1 = mapG e.1 ifK.1 := by rw [mapG_eq e.1 ifK, ok.e1 s, rr]; exact h1
    exact OnePoint.coe_ne_infty _ (mapG_inj ok.ch (rlK x).2 ifK.2 h2)
  have hmid : (Z s).run ((l + r) / 2) ∈ mapG e.1 '' s.physicalRay := c_arc h ok s ⟨by linarith, by linarith⟩
  have hmI : (l + r) / 2 ∈ I := ⟨by linarith [hlI.1, hrI.1], by linarith [hlI.2, hrI.2]⟩
  -- a cut of the walk
  have cut : ∀ c ∈ I, (Z s).run c ∉ mapG e.1 '' s.physicalRay → ∀ a ∈ I, ∀ b ∈ I, a ≤ c → c ≤ b →
      (Z s).run a ∈ mapG e.1 '' s.physicalRay → (Z s).run b ∈ mapG e.1 '' s.physicalRay → False := fun c hc hcn a ha b hb hac hcb h1 h2 => by
    have cl : ∀ p q : ℝ, IsClosed ((Z s).run '' Icc p q) := fun p q => (isCompact_Icc.image (N17_2Window.continuous_run (Z s))).isClosed
    obtain ⟨w, hw, ⟨t, ht, rfl⟩, ⟨t', ht', e'⟩⟩ := isPreconnected_closed_iff.1 hp _ _ (cl 0 c) (cl c 1) (fun w hw => by
      obtain ⟨t, ht, rfl⟩ := hin hw
      rcases le_total t c with h3 | h3
      · exact .inl ⟨t, ⟨ht.1, h3⟩, rfl⟩
      · exact .inr ⟨t, ⟨h3, ht.2⟩, rfl⟩) ⟨_, h1, a, ⟨ha.1, hac⟩, rfl⟩ ⟨_, h2, b, ⟨hcb, hb.2⟩, rfl⟩
    have h3 := hs ⟨hc.1.trans ht'.1, ht'.2⟩ ⟨ht.1, ht.2.trans hc.2⟩ e'
    have h4 : t = c := le_antisymm ht.2 (h3 ▸ ht'.1)
    exact hcn (h4 ▸ hw)
  intro w hw
  obtain ⟨t, ht, rfl⟩ := hin hw
  refine ⟨t, ⟨?_, ?_⟩, rfl⟩
  · by_contra hn
    exact cut l hlI hm0 t ht _ hmI (not_lt.1 hn) (by linarith) hw hmid
  · by_contra hn
    exact cut r hrI hm1 _ hmI t ht (by linarith) (not_lt.1 hn) hmid hw

/-- **The data give a disk of the pair.** -/
theorem c_disk : chm e ∈ Z.disks := by
  refine ⟨⟨(ends_mem ok .left).2, (ends_mem ok .right).2⟩, ⟨(ends_mem ok .left).1, (ends_mem ok .right).1⟩, fun s => (c_times h ok s).2, mapG e.1, ?_, c_bank h ok⟩
  have h1 := ok.ch.strip
  rw [z0, show mapG e.1 pole = cvD (e.1 ifK) from mapG_eq e.1 ifK] at h1
  exact h1

end

end IGBlueprint.Lib.N63_5Fin
