import IGBlueprint.Lib.N74_3FinGeo

/-!
# Node 74.3: the walls and the chords determine the projected path

`run_sat`: the joined path satisfies the conditions `Sat`, which determine a curve. `joins_uniq`, `joins_move`: the projection of the joined
path only depends on the projected walls and on the chords.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function

namespace IGBlueprint.Lib.N74_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl Gap
open IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N36_2Fin (dl dk scaled_dl)

variable {a c a' c' : Passage} {T T' : Set Lens} {B B' : Lens → Curve} {φ φ' : Lens → ℝ → ℝ} {S S' : ℝ → ℂ} {l l' : Lens}

/-- **The joined path satisfies the conditions which determine it.** -/
theorem run_sat (H : Run a c T B φ S) {Z : Set ℝ} {u w : Lens → ℝ} (W : Wal a c T a.pos Z u w) : Sat a c T B a.pos Z u w (strip S) := by
  obtain ⟨P,hP⟩ := H.exists_pos W
  obtain ⟨χ,hX⟩ := H.exists_ck
  have hB := H.toBase
  have la := H.str.la
  have sI : ∀ x : ℝ, Real.sigmoid x ∈ Icc (0:ℝ) 1 := fun x => Ioo_subset_Icc_self (sig_mem x)
  have hb := H.backwards W hP hX
  have m : ∀ {y}, y ∈ Icc (0:ℝ) 1 → pt (lineArc a.pos y) ∈ a.packedLine.trace :=
    fun {y} hy => by rw [packed_trace la]; exact ⟨_,⟨y,hy,rfl⟩,rfl⟩
  have hoff : ∀ {z : Sph}, z ∉ a.packedLine.trace ∩ c.packedLine.trace → ∀ s ∈ Icc (0:ℝ) 1,
      pt (stp S s) = z → ∃ l ∈ T, ∃ v ∈ Ioo (0:ℝ) 1, Real.sigmoid (φ l v) = s := by
    intro z hz s hs e
    have inj : ∀ {y}, y ∈ Z → stp S s ≠ lineArc a.pos y := fun h e' => hz (e ▸ e' ▸ (W.kon _ (W.Zs h)).2 h)
    rcases Icc_cases hs with rfl | rfl | h
    · exact absurd (by rw [stp_zero,lineArc_one]) (inj W.one)
    · exact absurd (by rw [stp_one,lineArc_zero]) (inj W.zero)
    · rcases H.cov (N29_5Fin.lt s) with ⟨l',hl',v,hv,e'⟩ | hz
      · exact ⟨l',hl',v,hv,by rw [e',sig_lt h]⟩
      · obtain ⟨y',hy',e'⟩ := W.hit _ hz
        exact absurd (by rw [stp_mid S h,e']) (inj hy')
  refine ⟨H.str,H.inc,H.one,H.ch,W,fun y hy => hb.1 (m hy),fun y hy y' hy' hyy => ?_,fun y hyZ => ?_,fun z hz1 hz2 => ?_,
    fun l hl => H.inward_eq W hP hX hl⟩
  · exact ((hb.2 _ (m hy) _ (m hy')).1 ((precedes_iff la hy hy').2 hyy)).2.2
  · have hy := W.Zs hyZ
    obtain ⟨s,hs,e⟩ := H.covers W hP hy
    unfold Curve.visits
    rw [hX.times,show {u ∈ Icc (0:ℝ) 1 | pt (stp S u) = pt (lineArc a.pos y)} = {s} from ?_,image_singleton,encard_singleton]
    ext r
    constructor
    · rintro ⟨hr,e'⟩
      exact hP.once hyZ hr hs (OnePoint.coe_injective e') e
    · rintro rfl; exact ⟨hs,congrArg pt e⟩
  · rw [hX.trace] at hz1
    obtain ⟨s,hs,e⟩ := hz1
    obtain ⟨l,hl,v,hv,rfl⟩ := hoff hz2 s hs e
    have hr : z ∈ closure l.room := e ▸ H.stp_room hl (Ioo_subset_Icc_self hv)
    refine ⟨l,hl,hr,?_⟩
    rw [hX.times,H.interval_eq W hP hX hl]
    rintro _ ⟨s',⟨hs',e'⟩,rfl⟩
    obtain ⟨l',hl',v',hv',rfl⟩ := hoff hz2 s' hs' e'
    have hr' : z ∈ closure l'.room := e' ▸ H.stp_room hl' (Ioo_subset_Icc_self hv')
    have := H.one l hl l' hl' (H.str.meet (H.inc l hl) (H.inc l' hl') hr hr' hz2)
    subst this
    have hvI := Ioo_subset_Icc_self hv'
    exact ⟨hX.mono.monotoneOn (sI _) (sI _) (hB.sig_mono hl i0 hvI hv'.1).le,hX.mono.monotoneOn (sI _) (sI _) (hB.sig_mono hl hvI i1 hv'.2).le⟩

/-- **One path through the lenses.** -/
theorem run_uniq (H : Run a c T B φ S) (H' : Run a c T B φ' S') : strip S = strip S' := by
  obtain ⟨s₀,s₁,t₀,t₁,-,W,-⟩ := exists_wal H.str H.inc H.all H.one
  exact (run_sat H W).uniq (run_sat H' W)

/-- The names of the chords outside `T` do not matter. -/
theorem run_congr (H : Run a c T B φ S) (hB : ∀ l ∈ T, B' l = B l) : Run a c T B' φ S :=
  run_time H (OrderIso.refl ℝ) (OrderIso.refl ℝ) rfl rfl hB

/-- The projection does not see the sheet. -/
theorem strip_deck {n : ℤ} (H : Run a c T B φ S) (H' : Run a' c' T' B' φ' fun s => deck n (S s)) :
    (strip fun s => deck n (S s)).map expPacked = (strip S).map expPacked := by
  rw [H.map_exp,H'.map_exp]
  refine N1_2.ofFun_congr fun u hu => ?_
  rcases Icc_cases hu with rfl | rfl | h
  · rw [estp_zero,estp_zero]
  · rw [estp_one,estp_one]
  · rw [estp_mid _ h,estp_mid _ h,N36_2Fin.exp_deck']

theorem joins_uniq {b : Lens → Curve} {y y' : Curve} (h : Joins a c T b y) (h' : Joins a c T b y') : y = y' := by
  obtain ⟨φ,S,H,rfl⟩ := h
  obtain ⟨φ',S',H',rfl⟩ := h'
  rw [run_uniq H H']

/-- **The projected path is determined by the projected walls and the chords.** -/
theorem joins_move {b b' : Lens → Curve} {y y' : Curve} {n : ℤ} {o o' : ℝ ≃o ℝ} (ea : a'.pos = deck n ∘ a.pos ∘ o)
    (ec : c'.pos = deck n ∘ c.pos ∘ o') (hT : ∀ l ∈ T, l.scaled) (hT' : ∀ l ∈ T', l.scaled)
    (hb : ∀ l ∈ T, ∀ l' ∈ T', points l'.dom = deck n '' points l.dom → b' l' = b l) (h : Joins a c T b y) (h' : Joins a' c' T' b' y') :
    y = y' := by
  obtain ⟨φ,S,H,rfl⟩ := h
  obtain ⟨φ',S',H',rfl⟩ := h'
  have H1 : Run ⟨a.I,a.pos ∘ o,a.arg,0⟩ ⟨c.I,c.pos ∘ o',c.arg,0⟩ T b φ S := run_time H o o' rfl rfl fun _ _ => rfl
  have H2 := H1.deck (m := n) (a' := ⟨a.I,deck n ∘ a.pos ∘ o,a.arg,0⟩) (c' := ⟨c.I,deck n ∘ c.pos ∘ o',c.arg,0⟩) (B' := fun l => b (dl l (-n)))
    ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ fun l _ => by rw [dl_neg]
  have H3 : Run a' c' {l | dl l (-n) ∈ T} (fun l => b (dl l (-n))) _ _ := run_time H2 (OrderIso.refl ℝ) (OrderIso.refl ℝ) ea ec fun _ _ => rfl
  obtain ⟨φ'',H4⟩ := run_swap (T' := T') (B' := b') H3 (fun l hl => scaled_dl.1 (hT _ hl)) H'.inc hT' (fun l hl => H'.all l (H3.inc l hl)) H'.one
    fun l hl l' hl' e => hb _ hl l' hl' (by
      rw [←e]
      show _ = deck n '' (deck (-n) '' points l.dom)
      rw [image_image]; simp only [deck_neg',image_id'])
  rw [←strip_deck H H2,run_uniq H4 H']

/-- The lenses of two such pairs of walls correspond to each other. -/
theorem lens_move {n : ℤ} {o o' : ℝ ≃o ℝ} (ea : a'.pos = deck n ∘ a.pos ∘ o) (ec : c'.pos = deck n ∘ c.pos ∘ o')
    (H : Str a c) (hl : l.incident a c) : (dl l n).incident a' c' := by
  have h1 : l.incident ⟨a'.I,a.pos ∘ o,a'.arg,0⟩ ⟨c'.I,c.pos ∘ o',c'.arg,0⟩ := N77_2Fin.incident_time H.la H.lc o o' rfl rfl hl
  have h2 : Str ⟨a'.I,a.pos ∘ o,a'.arg,0⟩ ⟨c'.I,c.pos ∘ o',c'.arg,0⟩ := str_time H o o' rfl rfl
  exact incident_shf h2 ⟨ea,rfl,rfl⟩ ⟨ec,rfl,rfl⟩ h1

theorem phys_eq {b : T → Curve} {y : Curve} (h : Joins a c T (ext T b) y) : phys a c T b = y :=
  joins_uniq (Classical.epsilon_spec (p := Joins a c T (ext T b)) ⟨y,h⟩) h

end IGBlueprint.Lib.N74_3Fin
