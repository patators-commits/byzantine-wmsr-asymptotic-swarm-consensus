module

public import ByzantineWmsrSwarmConsensus.Defs
public import Mathlib.Data.List.Sort
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

noncomputable section

set_option maxHeartbeats 2000000

namespace Stage3Shunt

open OperationalByzantineWMSR

def H {n : ℕ} (B : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ \ B

def TailRank (f : ℕ) (s : ℝ) (xs ys : List ℝ) : Prop :=
  ys.length ≤ xs.length ∧
  (∀ a : ℝ, a < s →
    (ys.filter (fun z => decide (z ≤ a))).length =
      (xs.filter (fun z => decide (z ≤ a))).length - f) ∧
  (∀ a : ℝ, s < a →
    (ys.filter (fun z => decide (a ≤ z))).length =
      (xs.filter (fun z => decide (a ≤ z))).length - f)

def A {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (B : Finset (Fin n)) (f : ℕ) (x : ℕ → Fin n → ℝ) : Prop :=
  B.card ≤ f ∧
  ∀ (t : ℕ) (v : Fin n), v ∉ B →
    ∃ (m : Fin n → ℝ) (ys : List ℝ),
      (∀ u, u ∉ B → m u = x t u) ∧
      TailRank f (x t v) (((G.neighborFinset v).sort (· ≤ ·)).map m) ys ∧
      x (t + 1) v = (x t v + ys.sum) / ((ys.length : ℝ) + 1)

def W {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (B : Finset (Fin n)) (f : ℕ) (S : Finset (Fin n)) : Prop :=
  ∀ T : Finset (Fin n), T ⊆ H B → T.Nonempty → Disjoint T S →
    ∃ v ∈ T, f < ((G.neighborFinset v \ T) \ B).card

def J {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (B : Finset (Fin n)) (f : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S ⊆ H B →
    W G B f S ∨ W G B f (H B \ S)

def rounds {n : ℕ} (B : Finset (Fin n)) : ℕ :=
  (H B).card - 1

def rate {n : ℕ} (B : Finset (Fin n)) : ℝ :=
  1 - 1 / (2 * (max (n : ℝ) 1) ^ rounds B)

def Band {n : ℕ} (B : Finset (Fin n)) (x : ℕ → Fin n → ℝ)
    (t : ℕ) (lo hi : ℝ) : Prop :=
  ∀ v, v ∉ B → lo ≤ x t v ∧ x t v ≤ hi

lemma cut (R : ℝ → ℝ → Prop) (P : ℝ → Prop) [DecidablePred P]
    (D : ℕ → List ℝ → List ℝ)
    (dz : ∀ l, D 0 l = l) (dn : ∀ k, D (k + 1) [] = [])
    (dc : ∀ k z l, D (k + 1) (z :: l) =
      if P z then D k l else z :: l)
    (k : ℕ) (l : List ℝ) (hl : l.Pairwise R) :
    (∀ z ∈ D k l, z ∈ l) ∧ (D k l).length ≤ l.length ∧
    (D k l).Pairwise R ∧
    (∀ q : ℝ → Bool, (∀ z, q z = true → P z) →
      (∀ z y, R z y → q y = true → q z = true) →
      ((D k l).filter q).length = (l.filter q).length - k) ∧
    (∀ q : ℝ → Bool, (∀ z, P z → q z = false) →
      (D k l).filter q = l.filter q) := by
  have empty (xs : List ℝ) (q : ℝ → Bool)
      (h : ∀ z ∈ xs, q z = true → False) : xs.filter q = [] := by
    cases e : xs.filter q with
    | nil => rfl
    | cons z zs =>
      have hz : z ∈ xs.filter q := by rw [e]; simp
      exact False.elim (h z (List.mem_filter.mp hz).1 (List.mem_filter.mp hz).2)
  induction k generalizing l with
  | zero =>
    rw [dz]
    exact ⟨fun _ h => h, le_rfl, hl, fun _ _ _ => by simp, fun _ _ => rfl⟩
  | succ k ih =>
    cases l with
    | nil => simp [dn]
    | cons z l =>
      obtain ⟨hz, ht⟩ := List.pairwise_cons.mp hl
      rw [dc]
      split
      · rename_i hp
        obtain ⟨hm, hn, hs, hc, hu⟩ := ih l ht
        refine ⟨fun y hy => List.mem_cons_of_mem _ (hm y hy),
          hn.trans (by simp), hs, ?_, ?_⟩
        · intro q hq hmono
          rw [hc q hq hmono]
          by_cases he : q z = true
          · simp only [List.filter_cons, if_pos he, List.length_cons]
            omega
          · have hnil := empty l q (fun y hy h => he (hmono z y (hz y hy) h))
            simp [List.filter_cons, he, hnil]
        · intro q hq
          rw [hu q hq]
          simp [List.filter_cons, hq z hp]
      · rename_i hp
        refine ⟨fun _ h => h, le_rfl, hl, ?_, fun _ _ => rfl⟩
        intro q hq hmono
        have hnil := empty (z :: l) q (by
          intro y hy he
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hp (hq _ he)
          · exact hp (hq z (hmono z y (hz y hy) he)))
        simp [hnil]

lemma ranks (f : ℕ) (s : ℝ) (xs : List ℝ) :
    let ys := (trimHigh f s (trimLow f s (xs.insertionSort (· ≤ ·))).reverse).reverse
    TailRank f s xs ys ∧ (∀ z ∈ ys, z ∈ xs) := by
  have ins (y : ℝ) (l : List ℝ) (hl : l.Pairwise (· ≤ ·)) :
      (l.orderedInsert (· ≤ ·) y).Perm (y :: l) ∧
      (l.orderedInsert (· ≤ ·) y).Pairwise (· ≤ ·) := by
    induction l with
    | nil => simp [List.orderedInsert_nil]
    | cons z l ih =>
      obtain ⟨hz, ht⟩ := List.pairwise_cons.mp hl
      rw [List.orderedInsert_cons]
      split
      · rename_i hy
        refine ⟨.refl _, List.pairwise_cons.mpr ⟨?_, hl⟩⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hy
        · exact hy.trans (hz a ha)
      · rename_i hy
        obtain ⟨hp, hs⟩ := ih ht
        refine ⟨(hp.cons z).trans (List.Perm.swap _ _ _),
          List.pairwise_cons.mpr ⟨?_, hs⟩⟩
        intro a ha
        rcases List.mem_cons.mp (hp.mem_iff.mp ha) with rfl | ha
        · exact le_of_not_ge hy
        · exact hz a ha
  have sort (l : List ℝ) :
      (l.insertionSort (· ≤ ·)).Perm l ∧
      (l.insertionSort (· ≤ ·)).Pairwise (· ≤ ·) := by
    induction l with
    | nil => simp [List.insertionSort_nil]
    | cons y l ih =>
      rw [List.insertionSort_cons]
      obtain ⟨hp, hs⟩ := ins y _ ih.2
      exact ⟨hp.trans (ih.1.cons y), hs⟩
  obtain ⟨hp, hs⟩ := sort xs
  let L := trimLow f s (xs.insertionSort (· ≤ ·))
  obtain ⟨lm, ln, ls, lc, lu⟩ :=
    cut (· ≤ ·) (fun z => z < s) (fun k => trimLow k s)
      (by intros; simp [trimLow]) (by intros; simp [trimLow])
      (by intros; simp [trimLow]) f _ hs
  have hrev : L.reverse.Pairwise (fun a b => b ≤ a) :=
    List.pairwise_reverse.mpr ls
  obtain ⟨um, un, _, uc, uu⟩ :=
    cut (fun a b => b ≤ a) (fun z => s < z) (fun k => trimHigh k s)
      (by intros; simp [trimHigh]) (by intros; simp [trimHigh])
      (by intros; simp [trimHigh]) f _ hrev
  have rev (l : List ℝ) (q : ℝ → Bool) :
      (l.reverse.filter q).length = (l.filter q).length :=
    ((List.reverse_perm l).filter q).length_eq
  dsimp only
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [List.length_reverse]
    apply un.trans
    rw [List.length_reverse]
    exact ln.trans hp.length_eq.le
  · intro a ha
    let q := fun z : ℝ => decide (z ≤ a)
    have hu : ∀ z : ℝ, s < z → q z = false := by
      intro z hz
      simp [q, not_le.mpr (ha.trans hz)]
    have hq : ∀ z, q z = true → z < s :=
      fun z h => lt_of_le_of_lt (of_decide_eq_true h) ha
    have hm : ∀ z y : ℝ, z ≤ y → q y = true → q z = true :=
      fun z y h e => decide_eq_true (h.trans (of_decide_eq_true e))
    rw [rev, uu q hu, rev, lc q hq hm, (hp.filter q).length_eq]
  · intro a ha
    let q := fun z : ℝ => decide (a ≤ z)
    have hu : ∀ z : ℝ, z < s → q z = false := by
      intro z hz
      simp [q, not_le.mpr (hz.trans ha)]
    have hq : ∀ z, q z = true → s < z :=
      fun z h => lt_of_lt_of_le ha (of_decide_eq_true h)
    have hm : ∀ z y : ℝ, y ≤ z → q y = true → q z = true :=
      fun z y h e => decide_eq_true ((of_decide_eq_true e).trans h)
    rw [rev, uc q hq hm, rev, lu q hu, (hp.filter q).length_eq]
  · intro z hz
    exact hp.mem_iff.mp (lm z (List.mem_reverse.mp (um z (List.mem_reverse.mp hz))))

lemma enter {n f : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {B : Finset (Fin n)} {x₀ : Fin n → ℝ}
    {attack : ℕ → Fin n → Fin n → ℝ}
    (h : IsValidAttackSchedule G B f x₀ attack) :
    A G B f (wmsrTrajectory G B f attack x₀) := by
  refine ⟨h.1, ?_⟩
  intro t v hv
  let s := wmsrTrajectory G B f attack x₀ t v
  let raw := ((G.neighborFinset v).sort (· ≤ ·)).map (fun u => attack t u v)
  let ys := (trimHigh f s (trimLow f s (raw.insertionSort (· ≤ ·))).reverse).reverse
  refine ⟨fun u => attack t u v, ys, fun u hu => h.2 t u v hu,
    (ranks f s raw).1, ?_⟩
  rw [wmsrTrajectory, wmsrStep, if_neg hv] <;> rfl

lemma robust_J {n f : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {B : Finset (Fin n)} (hb : B.card ≤ f)
    (hr : IsRRobust G (2 * f + 1)) : J G B f := by
  have loss (X : Finset (Fin n)) (hx : 2 * f + 1 ≤ X.card) :
      f < (X \ B).card := by
    have hs : X ⊆ (X \ B) ∪ B := by
      intro v hv
      by_cases h : v ∈ B
      · exact Finset.mem_union.mpr (Or.inr h)
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hv, h⟩))
    have hc : X.card ≤ (X \ B).card + B.card :=
      (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
    omega
  intro S _
  by_cases hW : W G B f S
  · exact Or.inl hW
  right
  intro U _ hU hdU
  by_contra hbad
  apply hW
  intro T ht hT hdT
  have hd : Disjoint T U := by
    refine Finset.disjoint_left.mpr ?_
    intro v hv hu
    exact Finset.disjoint_left.mp hdU hu
      (Finset.mem_sdiff.mpr ⟨ht hv, Finset.disjoint_left.mp hdT hv⟩)
  rcases hr T U hT hU hd with ⟨v, hv, he⟩ | ⟨v, hv, he⟩
  · exact ⟨v, hv, loss _ he⟩
  · exact False.elim (hbad ⟨v, hv, loss _ he⟩)

lemma gain {n f : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {B : Finset (Fin n)} {x : ℕ → Fin n → ℝ} (ha : A G B f x)
    (t : ℕ) (v : Fin n) (hv : v ∉ B) (a b d : ℝ)
    (ho : a = 1 ∨ a = -1) (hd : 0 ≤ d)
    (hn : ∀ u, u ∉ B → 0 ≤ a * x t u + b)
    (hw : d ≤ a * x t v + b ∨
      ∃ D : Finset (Fin n), D ⊆ G.neighborFinset v ∧ f < D.card ∧
        ∀ u ∈ D, u ∉ B ∧ d ≤ a * x t u + b) :
    d / max (n : ℝ) 1 ≤ a * x (t + 1) v + b := by
  obtain ⟨m, ys, hm, hr, hx⟩ := ha.2 t v hv
  let N := G.neighborFinset v
  let l := N.sort (· ≤ ·)
  let g := fun z : ℝ => a * z + b
  have count (q : ℝ → Bool) :
      ((l.map m).filter q).length =
        (N.filter (fun u => q (m u) = true)).card := by
    have eq (L : List (Fin n)) :
        (L.map m).filter q = (L.filter (fun u => q (m u))).map m := by
      induction L with
      | nil => rfl
      | cons u L ih =>
        cases h : q (m u) <;> simp [List.filter_cons, h, ih]
    have hl : l.Nodup := by
      unfold l
      apply Finset.sort_nodup
    rw [eq, List.length_map, ← List.toFinset_card_of_nodup (hl.filter _)]
    congr 1
    ext u
    simp [l]
  have rank (c : ℝ) (hc : c < g (x t v)) :
      (ys.filter (fun z => decide (g z ≤ c))).length =
        (N.filter (fun u => g (m u) ≤ c)).card - f := by
    obtain ⟨z, rfl⟩ : ∃ z, c = g z := by
      rcases ho with h | h
      · exact ⟨c - b, by simp [g, h]⟩
      · exact ⟨b - c, by dsimp [g]; rw [h]; ring⟩
    have eq :
        (ys.filter (fun y => decide (g y ≤ g z))).length =
          ((l.map m).filter (fun y => decide (g y ≤ g z))).length - f := by
      rcases ho with h | h
      · have hz : z < x t v := by simpa [g, h] using hc
        have e : (fun y => decide (g y ≤ g z)) =
            (fun y : ℝ => decide (y ≤ z)) := by
          funext y
          simp [g, h]
        rw [e]
        exact hr.2.1 z hz
      · have hz : x t v < z := by
          dsimp only [g] at hc
          rw [h] at hc
          linarith
        have e : (fun y => decide (g y ≤ g z)) =
            (fun y : ℝ => decide (z ≤ y)) := by
          funext y
          simp only [g, h, neg_one_mul, add_le_add_iff_right, neg_le_neg_iff]
        rw [e]
        exact hr.2.2 z hz
    rw [eq, count]
    simp
  have safe (z : ℝ) (hz : z ∈ ys) : 0 ≤ g z := by
    by_contra! hneg
    have he := rank (g z) (hneg.trans_le (hn v hv))
    have hs : N.filter (fun u => g (m u) ≤ g z) ⊆ B := by
      intro u hu
      by_contra hu'
      have h := (Finset.mem_filter.mp hu).2
      rw [hm u hu'] at h
      exact (not_lt_of_ge (hn u hu')) (h.trans_lt hneg)
    have hc := (Finset.card_le_card hs).trans ha.1
    rw [Nat.sub_eq_zero_of_le hc] at he
    have hz' : z ∈ ys.filter (fun y => decide (g y ≤ g z)) :=
      List.mem_filter.mpr ⟨hz, by simp⟩
    have hnil : ys.filter (fun y => decide (g y ≤ g z)) = [] :=
      List.length_eq_zero_iff.mp he
    rw [hnil] at hz'
    simp at hz'
  have wit : ∃ z ∈ x t v :: ys, d ≤ g z := by
    by_cases h : d ≤ g (x t v)
    · exact ⟨x t v, by simp, h⟩
    obtain ⟨D, hD, hc, hu⟩ := hw.resolve_left h
    have hs : D ⊆ N.filter (fun u => d ≤ g (m u)) := by
      intro u hmem
      obtain ⟨hb, he'⟩ := hu u hmem
      exact Finset.mem_filter.mpr ⟨hD hmem, by rw [hm u hb]; exact he'⟩
    have he' :
        (ys.filter (fun z => decide (d ≤ g z))).length =
          (N.filter (fun u => d ≤ g (m u))).card - f := by
      obtain ⟨z, rfl⟩ : ∃ z, d = g z := by
        rcases ho with h' | h'
        · exact ⟨d - b, by simp [g, h']⟩
        · exact ⟨b - d, by dsimp [g]; rw [h']; ring⟩
      have eq :
          (ys.filter (fun y => decide (g z ≤ g y))).length =
            ((l.map m).filter (fun y => decide (g z ≤ g y))).length - f := by
        rcases ho with h' | h'
        · have hz : x t v < z := by
            have := lt_of_not_ge h
            simpa [g, h'] using this
          have e : (fun y => decide (g z ≤ g y)) =
              (fun y : ℝ => decide (z ≤ y)) := by funext y; simp [g, h']
          rw [e]
          exact hr.2.2 z hz
        · have hz : z < x t v := by
            have hh := lt_of_not_ge h
            dsimp only [g] at hh
            rw [h'] at hh
            linarith
          have e : (fun y => decide (g z ≤ g y)) =
              (fun y : ℝ => decide (y ≤ z)) := by
            funext y
            simp only [g, h', neg_one_mul, add_le_add_iff_right, neg_le_neg_iff]
          rw [e]
          exact hr.2.1 z hz
      rw [eq, count]
      simp
    have hp : 0 < (ys.filter (fun z => decide (d ≤ g z))).length := by
      rw [he']
      exact Nat.sub_pos_of_lt (hc.trans_le (Finset.card_le_card hs))
    cases e : ys.filter (fun z => decide (d ≤ g z)) with
    | nil => rw [e] at hp; simp at hp
    | cons z zs =>
      have hz : z ∈ ys.filter (fun y => decide (d ≤ g y)) := by rw [e]; simp
      exact ⟨z, List.mem_cons_of_mem _ (List.mem_filter.mp hz).1,
        of_decide_eq_true (List.mem_filter.mp hz).2⟩
  have total (L : List ℝ) (hL : ∀ z ∈ L, 0 ≤ g z) :
      0 ≤ a * L.sum + (L.length : ℝ) * b ∧
      ∀ z ∈ L, g z ≤ a * L.sum + (L.length : ℝ) * b := by
    induction L with
    | nil => simp
    | cons y L ih =>
      obtain ⟨h₀, h₁⟩ := ih (fun z hz => hL z (List.mem_cons_of_mem _ hz))
      have hy := hL y (by simp)
      rw [List.sum_cons, List.length_cons, Nat.cast_succ]
      have eq : a * (y + L.sum) + ((L.length : ℝ) + 1) * b =
          g y + (a * L.sum + (L.length : ℝ) * b) := by dsimp [g]; ring
      rw [eq]
      refine ⟨add_nonneg hy h₀, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact le_add_of_nonneg_right h₀
      · exact (h₁ z hz).trans (le_add_of_nonneg_left hy)
  obtain ⟨z, hz, hd'⟩ := wit
  have ht := (total (x t v :: ys) (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hn v hv
    · exact safe y hy)).2 z hz
  rw [List.sum_cons, List.length_cons, Nat.cast_succ] at ht
  have hlen : ys.length ≤ N.card := by
    simpa [N] using hr.1
  have hcard := Finset.card_le_univ (insert v N)
  have hvN : v ∉ N := by simp [N]
  rw [Finset.card_insert_of_notMem hvN, Fintype.card_fin] at hcard
  have hden : (ys.length : ℝ) + 1 ≤ max (n : ℝ) 1 := by
    apply le_trans _ (le_max_left _ _)
    exact_mod_cast (show ys.length + 1 ≤ n by omega)
  have hpos : 0 < (ys.length : ℝ) + 1 := by positivity
  apply (div_le_div_of_nonneg_left hd hpos hden).trans
  apply (div_le_iff₀ hpos).mpr
  refine (hd'.trans ht).trans_eq ?_
  rw [hx]
  field_simp
  <;> ring

lemma band_step {n f : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {B : Finset (Fin n)} {x : ℕ → Fin n → ℝ}
    (ha : A G B f x) (hj : J G B f) :
    0 ≤ rate B ∧ rate B < 1 ∧
    ∀ (t : ℕ) (lo hi : ℝ), Band B x t lo hi →
      (∀ s : ℕ, t ≤ s → Band B x s lo hi) ∧
      ∃ l r : ℝ, Band B x (t + rounds B) l r ∧
        r - l ≤ rate B * (hi - lo) := by
  have hp : (1 : ℝ) ≤ (max (n : ℝ) 1) ^ rounds B :=
    one_le_pow₀ (le_max_right _ _)
  have hd : (1 : ℝ) ≤ 2 * (max (n : ℝ) 1) ^ rounds B := by linarith
  have hd' : (0 : ℝ) < 2 * (max (n : ℝ) 1) ^ rounds B :=
    lt_of_lt_of_le zero_lt_one hd
  have hq₀ : 0 ≤ rate B := by
    unfold rate
    exact sub_nonneg.mpr ((div_le_iff₀ hd').mpr (by simpa using hd))
  have hq₁ : rate B < 1 := sub_lt_self _ (div_pos zero_lt_one hd')
  refine ⟨hq₀, hq₁, ?_⟩
  intro t lo hi ht
  have keep (s : ℕ) (hs : t ≤ s) : Band B x s lo hi := by
    induction s, hs using Nat.le_induction with
    | base => exact ht
    | succ s _ ih =>
      intro v hv
      have hl := gain ha s v hv 1 (-lo) 0 (Or.inl rfl) le_rfl
        (fun u hu => by linarith [(ih u hu).1])
        (Or.inl (by linarith [(ih v hv).1]))
      have hu := gain ha s v hv (-1) hi 0 (Or.inr rfl) le_rfl
        (fun u hu => by linarith [(ih u hu).2])
        (Or.inl (by linarith [(ih v hv).2]))
      rw [zero_div] at hl hu
      constructor <;> linarith
  let S := (H B).filter (fun v => (lo + hi) / 2 ≤ x t v)
  let δ := (1 - rate B) * (hi - lo)
  have hS : S ⊆ H B := fun _ hv => (Finset.mem_filter.mp hv).1
  have spread (a b : ℝ) (ho : a = 1 ∨ a = -1)
      (U : Finset (Fin n)) (hW : W G B f U)
      (hseed : ∀ u ∈ U, (hi - lo) / 2 ≤ a * x t u + b)
      (hbase : ∀ s, t ≤ s → ∀ u, u ∉ B → 0 ≤ a * x s u + b) :
      ∀ v, v ∉ B → δ ≤ a * x (t + rounds B) v + b := by
    intro v hv
    have hwidth : 0 ≤ hi - lo := sub_nonneg.mpr ((ht v hv).1.trans (ht v hv).2)
    let M := max (n : ℝ) 1
    have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let d := fun k : ℕ => (hi - lo) / (2 * M ^ k)
    let T := fun k : ℕ =>
      (H B).filter (fun u => a * x (t + k) u + b < d k)
    have subH (k : ℕ) : T k ⊆ H B := fun _ h => (Finset.mem_filter.mp h).1
    have next (k : ℕ) : d (k + 1) = d k / M := by
      dsimp only [d]
      rw [pow_succ]
      field_simp
      <;> ring
    have outside (k : ℕ) (u : Fin n) (hu : u ∉ B) (hout : u ∉ T k) :
        d k ≤ a * x (t + k) u + b := by
      by_contra! h
      exact hout (Finset.mem_filter.mpr ⟨by simp [H, hu], h⟩)
    have move (k : ℕ) (u : Fin n) (hu : u ∈ T (k + 1)) :
        u ∈ T k ∧ ¬ f < ((G.neighborFinset u \ T k) \ B).card := by
      obtain ⟨hm, hlt⟩ := Finset.mem_filter.mp hu
      have hb : u ∉ B := (Finset.mem_sdiff.mp hm).2
      rw [next] at hlt
      have hdk : 0 ≤ d k := div_nonneg hwidth (by positivity)
      have hstep := gain ha (t + k) u hb a b (d k) ho hdk
        (hbase _ (Nat.le_add_right _ _))
      constructor
      · by_contra h
        exact (not_le_of_gt hlt) (hstep (Or.inl (outside k u hb h)))
      · intro hc
        apply (not_le_of_gt hlt)
        apply hstep
        right
        refine ⟨(G.neighborFinset u \ T k) \ B, ?_, hc, ?_⟩
        · intro w hw
          exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).1
        · intro w hw
          obtain ⟨hw', hb'⟩ := Finset.mem_sdiff.mp hw
          exact ⟨hb', outside k w hb' (Finset.mem_sdiff.mp hw').2⟩
    have sub (k : ℕ) : T (k + 1) ⊆ T k :=
      fun u hu => (move k u hu).1
    have strict (k : ℕ) (hn : (T k).Nonempty) (hj' : Disjoint (T k) U) :
        (T k).card < (H B).card ∧ (T (k + 1)).card < (T k).card := by
      obtain ⟨u, hu, hc⟩ := hW _ (subH k) hn hj'
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hc)
      obtain ⟨hw', hb⟩ := Finset.mem_sdiff.mp hw
      have hwH : w ∈ H B := by simp [H, hb]
      exact ⟨Finset.card_lt_card ⟨subH k, fun h => (Finset.mem_sdiff.mp hw').2 (h hwH)⟩,
        Finset.card_lt_card ⟨sub k, fun h => (move k u (h hu)).2 hc⟩⟩
    have descend (k : ℕ) : Disjoint (T k) U ∧
        ((T k).Nonempty → (T k).card + k < (H B).card) := by
      induction k with
      | zero =>
        have hdis : Disjoint (T 0) U := by
          refine Finset.disjoint_left.mpr ?_
          intro u hu hu'
          have h := (Finset.mem_filter.mp hu).2
          simp only [d, pow_zero, mul_one, Nat.add_zero] at h
          exact (not_lt_of_ge (hseed u hu')) h
        exact ⟨hdis, fun hn => by simpa using (strict 0 hn hdis).1⟩
      | succ k ih =>
        refine ⟨Finset.disjoint_left.mpr (fun u hu =>
          Finset.disjoint_left.mp ih.1 (sub k hu)), ?_⟩
        rintro ⟨u, hu⟩
        have hn : (T k).Nonempty := ⟨u, sub k hu⟩
        have h₁ := ih.2 hn
        have h₂ := (strict k hn ih.1).2
        omega
    have hout : v ∉ T (rounds B) := by
      intro h
      have h₁ := (descend (rounds B)).2 ⟨v, h⟩
      have h₂ := Finset.card_pos.mpr (show (T (rounds B)).Nonempty from ⟨v, h⟩)
      unfold rounds at h₁ h₂
      omega
    have he : δ = d (rounds B) := by
      dsimp only [δ, rate, d, M]
      rw [sub_sub_cancel]
      simp only [div_eq_mul_inv]
      ring
    rw [he]
    exact outside _ v hv hout
  refine ⟨keep, ?_⟩
  rcases hj S hS with h | h
  · refine ⟨lo + δ, hi, ?_, le_of_eq ?_⟩
    · intro v hv
      have hg := spread 1 (-lo) (Or.inl rfl) S h
        (fun u hu => by linarith [(Finset.mem_filter.mp hu).2])
        (fun s hs u hu => by linarith [(keep s hs u hu).1]) v hv
      exact ⟨by linarith, (keep _ (Nat.le_add_right _ _) v hv).2⟩
    · dsimp only [δ]
      ring
  · refine ⟨lo, hi - δ, ?_, le_of_eq ?_⟩
    · intro v hv
      have hg := spread (-1) hi (Or.inr rfl) (H B \ S) h (by
        intro u hu
        obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp hu
        have hlt : x t u < (lo + hi) / 2 :=
          lt_of_not_ge (fun he => hn (Finset.mem_filter.mpr ⟨hm, he⟩))
        linarith) (fun s hs u hu => by linarith [(keep s hs u hu).2]) v hv
      exact ⟨(keep _ (Nat.le_add_right _ _) v hv).1, by linarith⟩
    · dsimp only [δ]
      ring

def level (f : ℕ) (v : Fin (4 * f + 2)) : ℝ :=
  if v.val < 2 * f + 1 then 0 else 1

def twins (f : ℕ) : SimpleGraph (Fin (4 * f + 2)) :=
  SimpleGraph.fromRel (fun u v => level f u = level f v)

lemma twins_fixed (f : ℕ) [DecidableRel (twins f).Adj] :
    (∀ v, 2 * f ≤ ((twins f).neighborFinset v).card) ∧
    wmsrStep (twins f) ∅ f (fun u _ => level f u) (level f) = level f := by
  have adj (v w : Fin (4 * f + 2)) :
      (twins f).Adj v w ↔ v ≠ w ∧ level f v = level f w := by
    change (v ≠ w ∧ (level f v = level f w ∨ level f w = level f v)) ↔ _
    constructor
    · rintro ⟨hne, h | h⟩
      · exact ⟨hne, h⟩
      · exact ⟨hne, h.symm⟩
    · rintro ⟨hne, h⟩
      exact ⟨hne, Or.inl h⟩
  constructor
  · intro v
    let o := if v.val < 2 * f + 1 then 0 else 2 * f + 1
    have ho : o = 0 ∨ o = 2 * f + 1 := by
      unfold o
      split <;> simp
    let F : Fin (2 * f + 1) → Fin (4 * f + 2) :=
      fun i => ⟨i.val + o, by have := i.isLt; omega⟩
    have hinj : Function.Injective F := by
      intro i j h
      have he := congrArg Fin.val h
      change i.val + o = j.val + o at he
      exact Fin.ext (Nat.add_right_cancel he)
    have he (i : Fin (2 * f + 1)) : level f v = level f (F i) := by
      have hi := i.isLt
      by_cases h : v.val < 2 * f + 1
      · simp [level, F, o, h, hi]
      · have hn : ¬i.val + (2 * f + 1) < 2 * f + 1 := by omega
        simp [level, F, o, h, hn]
    let N := (twins f).neighborFinset v
    have hs : Finset.univ.image F ⊆ insert v N := by
      intro w hw
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
      by_cases h : v = F i
      · exact Finset.mem_insert.mpr (Or.inl h.symm)
      · apply Finset.mem_insert.mpr
        right
        have ha : (twins f).Adj v (F i) := (adj v (F i)).mpr ⟨h, he i⟩
        simpa [N] using ha
    have hc := Finset.card_le_card hs
    have hv : v ∉ N := by simp [N]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
      Fintype.card_fin, Finset.card_insert_of_notMem hv] at hc
    change 2 * f ≤ N.card
    omega
  · funext v
    let raw := (((twins f).neighborFinset v).sort (· ≤ ·)).map (level f)
    let ys := (trimHigh f (level f v)
      (trimLow f (level f v) (raw.insertionSort (· ≤ ·))).reverse).reverse
    have hall (z : ℝ) (hz : z ∈ ys) : z = level f v := by
      have hr := (ranks f (level f v) raw).2 z hz
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
      have hm : u ∈ (twins f).neighborFinset v := by simpa using hu
      have ha : (twins f).Adj v u := by simpa using hm
      exact ((adj v u).mp ha).2.symm
    have total (l : List ℝ) (hl : ∀ z ∈ l, z = level f v) :
        l.sum = (l.length : ℝ) * level f v := by
      induction l with
      | nil => simp
      | cons z l ih =>
        rw [List.sum_cons, List.length_cons, Nat.cast_succ,
          hl z (by simp), ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))]
        ring
    rw [wmsrStep, if_neg (Finset.notMem_empty v)]
    change (level f v + ys.sum) / ((ys.length : ℝ) + 1) = level f v
    rw [total ys hall]
    apply (div_eq_iff (by positivity : (ys.length : ℝ) + 1 ≠ 0)).mpr
    ring

end Stage3Shunt

namespace OperationalByzantineWMSR

open scoped Classical

theorem resilient_asymptotic_wmsr_consensus_and_degree_insufficiency :
    (∀ (n f : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (B : Finset (Fin n)) (x₀ : Fin n → ℝ) (attack : ℕ → Fin n → Fin n → ℝ) (lo hi : ℝ),
      IsRRobust G (2 * f + 1) →
      IsValidAttackSchedule G B f x₀ attack →
      (∀ u, u ∉ B → lo ≤ x₀ u ∧ x₀ u ≤ hi) →
      (∀ t v, v ∉ B →
        lo ≤ wmsrTrajectory G B f attack x₀ t v ∧ wmsrTrajectory G B f attack x₀ t v ≤ hi) ∧
      (∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ t ≥ T, ∀ u w : Fin n, u ∉ B → w ∉ B →
        |wmsrTrajectory G B f attack x₀ t u - wmsrTrajectory G B f attack x₀ t w| < ε)) ∧
    (∀ f : ℕ, 1 ≤ f →
      ∃ (G : SimpleGraph (Fin (4 * f + 2))) (_ : DecidableRel G.Adj)
        (x₀ : Fin (4 * f + 2) → ℝ) (u w : Fin (4 * f + 2)),
        (∀ v, 2 * f ≤ (G.neighborFinset v).card) ∧
        (∃ attack : ℕ → Fin (4 * f + 2) → Fin (4 * f + 2) → ℝ,
          IsValidAttackSchedule G ∅ f x₀ attack ∧
          ∀ t : ℕ, |wmsrTrajectory G ∅ f attack x₀ t u - wmsrTrajectory G ∅ f attack x₀ t w| = 1)) := by
  constructor
  · intro n f G inst B x₀ attack lo hi hr hv hinit
    let x := wmsrTrajectory G B f attack x₀
    have ha := Stage3Shunt.enter hv
    have hj := Stage3Shunt.robust_J hv.1 hr
    obtain ⟨hq₀, hq₁, step⟩ := Stage3Shunt.band_step ha hj
    have h0 : Stage3Shunt.Band B x 0 lo hi := by
      simpa only [Stage3Shunt.Band, x, wmsrTrajectory] using hinit
    refine ⟨fun t => (step 0 lo hi h0).1 t (Nat.zero_le _), ?_⟩
    intro ε hε
    have iterate : ∀ k : ℕ, ∃ l r : ℝ,
        Stage3Shunt.Band B x (k * Stage3Shunt.rounds B) l r ∧
        r - l ≤ Stage3Shunt.rate B ^ k * (hi - lo) := by
      intro k
      induction k with
      | zero =>
        refine ⟨lo, hi, ?_, ?_⟩
        · simpa only [Nat.zero_mul] using h0
        · simp
      | succ k ih =>
        obtain ⟨l, r, hband, hwidth⟩ := ih
        obtain ⟨l', r', hband', hwidth'⟩ := (step _ _ _ hband).2
        refine ⟨l', r', ?_, ?_⟩
        · rw [Nat.succ_mul]
          exact hband'
        · rw [pow_succ', mul_assoc]
          exact hwidth'.trans (mul_le_mul_of_nonneg_left hwidth hq₀)
    obtain ⟨k, hk⟩ :
        ∃ k : ℕ, Stage3Shunt.rate B ^ k * (hi - lo) < ε := by
      by_cases hw : 0 < hi - lo
      · obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε hw) hq₁
        exact ⟨k, (lt_div_iff₀ hw).mp hk⟩
      · refine ⟨0, ?_⟩
        simpa only [pow_zero, one_mul] using
          (lt_of_le_of_lt (le_of_not_gt hw) hε)
    obtain ⟨l, r, hband, hwidth⟩ := iterate k
    refine ⟨k * Stage3Shunt.rounds B, ?_⟩
    intro t ht u w hu hw
    have hb := (step _ _ _ hband).1 t ht
    have he : r - l < ε := lt_of_le_of_lt hwidth hk
    have huw := lt_of_le_of_lt (sub_le_sub (hb u hu).2 (hb w hw).1) he
    have hwu := lt_of_le_of_lt (sub_le_sub (hb w hw).2 (hb u hu).1) he
    exact abs_lt.mpr ⟨by simpa only [neg_sub] using neg_lt_neg hwu, huw⟩
  · intro f _
    letI d : DecidableRel (Stage3Shunt.twins f).Adj :=
      fun _ _ => Classical.propDecidable _
    obtain ⟨hdeg, hfix⟩ := Stage3Shunt.twins_fixed f
    let u : Fin (4 * f + 2) := ⟨0, by omega⟩
    let w : Fin (4 * f + 2) := ⟨2 * f + 1, by omega⟩
    let attack : ℕ → Fin (4 * f + 2) → Fin (4 * f + 2) → ℝ :=
      fun _ i _ => Stage3Shunt.level f i
    have htraj : ∀ t : ℕ,
        wmsrTrajectory (Stage3Shunt.twins f) ∅ f attack (Stage3Shunt.level f) t =
          Stage3Shunt.level f := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [wmsrTrajectory, ih]
        exact hfix
    refine ⟨Stage3Shunt.twins f, d, Stage3Shunt.level f, u, w,
      hdeg, attack, ⟨?_, ?_⟩, ?_⟩
    · simp
    · intro t i j _
      rw [htraj t] <;> rfl
    · intro t
      rw [htraj t]
      simp [Stage3Shunt.level, u, w]

end OperationalByzantineWMSR

end
