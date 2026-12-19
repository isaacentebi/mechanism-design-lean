"""Propose a finite decision model from the rules a person actually described."""

import re
from fractions import Fraction

_WORDS = {
    word: i
    for i, word in enumerate(
        "zero one two three four five six seven eight nine ten eleven twelve "
        "thirteen fourteen fifteen sixteen seventeen eighteen nineteen".split()
    )
}
_TENS = {
    word: 10 * i for i, word in enumerate("twenty thirty forty fifty sixty seventy eighty ninety".split(), 2)
}
_NUMBER_WORD = re.compile(
    r"\b(?:(" + "|".join(_TENS) + r")(?: (" + "|".join(_WORDS) + r"))?|(" + "|".join(_WORDS) + r"))\b"
)
_N = r"[+-]?(?:\d+/\d+|\d*\.\d+|\d+)%?"
_UNIT = r"(?:\s+(?:points?|tokens?|credits?|dollars?|units?))?"
_LIST = re.compile(rf"(?<![\w./]){_N}{_UNIT}(?:\s*(?:,\s*(?:and |or )?|\band |\bor |\bvs |\|){_N}{_UNIT})+")
_ACTOR = (
    r"(?:bots?|agents?|models?|bidders?|participants?|workers?|players?|firms?|suppliers?|"
    r"contractors?|buyers?|sellers?|teams?|forecasters?|ais?|people|persons?)"
)
_BID = r"(?:bids?|quotes?|reports?|offers?|prices?|costs?|claims?|amounts?|values?|estimates?)"
_TIE = r"(?:tie[sd]?|draws?|equal (?:bids|quotes|reports))"
_OUTSIDE = r"(?:outside (?:option|payoff)|exit(?:ing)?|stay(?:ing)? out|opt(?:ing)? out|abstain(?:ing)?|withdraw(?:ing)?|leav(?:e|ing)|sitting out)"
_ENTRY = r"(?:entry|participation|registration|joining)"
_JOINS = _UNIT + r" (?:to (?:enter|join|participate)|entry fee)\b"
_LEAVES = (
    _UNIT
    + r" (?:(?:for|by) (?:not participating|leaving|opting out|walking away)|if (?:they|it) (?:leave|decline|opt out))\b"
)


def _normal(text):
    s = text.lower().replace("’", "'").replace("−", "-")
    s = re.sub(r"(?<=\w)-(?=[a-z])", " ", s)
    s = re.sub(r"[$€£{}\[\]()]|(?<=\d),(?=\d{3}\b)", "", s)
    s = re.sub(r"\s+", " ", s).strip()
    s = re.sub(r"\b(?:a |one )?half\b", "1/2", s)
    s = re.sub(r"\b(?:a |one )quarter\b", "1/4", s)
    s = re.sub(r"\bthree quarters\b", "3/4", s)
    for symbol, part in zip("¼½¾⅓⅔⅛⅜⅝⅞", "1/4 1/2 3/4 1/3 2/3 1/8 3/8 5/8 7/8".split()):
        if symbol in s:
            s = re.sub(rf"(\d*){symbol}", lambda m: str(int(m[1] or 0) + Fraction(part)), s)
    s = _NUMBER_WORD.sub(lambda m: str(_TENS.get(m[1], 0) + _WORDS.get(m[2] or m[3], 0)), s)
    for word, multiplier in [("hundred", 100), ("thousand", 1000), ("million", 1000000)]:
        s = re.sub(rf"\b(a|\d+) {word}\b", lambda m: str((1 if m[1] == "a" else int(m[1])) * multiplier), s)
    s = re.sub(r"(\d+) (?:times )?(?:out of|in) (\d+)\b", r"\1/\2", s)
    return re.sub(r"(?<=\d) *(?:per ?cent\b|%)", "%", s)


def _number(s):
    if s.endswith("%"):
        return str(Fraction(s[:-1]) / 100)
    return str(Fraction(s))


def _names(text):
    # Only use a list of proper names in subject position.
    text = re.sub(rf"(?i:\b{_ACTOR}) (?=[A-Z]\w*\b)", "", text)
    name = r"[A-Z]\w*\b"
    m = re.search(
        rf"\b({name}(?:,\s*{name})*,? (?:and|&) {name}) "
        rf"(?i:each|both|are|bid|compete|value|have|face|submit|report|want|know)\b",
        text,
    )
    if m:
        names = re.split(r",? (?:and|&) |,\s*", m[1])
        if all(n.lower() not in _WORDS and not re.fullmatch(_ACTOR, n.lower()) for n in names):
            return names


def _numbers(s, kind, put, ask):
    """Read lists next to their role, never all numbers in a sentence."""
    s = re.sub(
        r"\b(value[s]?|worth|cost[s]?) (?:1|one|a|the) (?:seat|job|prize|task|item|contract|unit|award) ",
        r"\1 ",
        s,
    )
    for match in _LIST.finditer(s):
        before = re.split(r"[;!?]|\.(?!\d)", s[: match.start()])[-1].strip()
        after = s[match.end() :].strip()
        raw = re.findall(_N, match[0])
        prior = re.search(
            r"\b(?:prior|weights?|with probabilit(?:y|ies)|with chances?|likelihoods?|"
            r"distribution|probabilities of (?:each|the) (?:type|value|cost))\b[^,\d]*$",
            before,
        )
        if (kind == "forecast" or prior) and raw[-1].endswith("%") and "%" not in "".join(raw[:-1]):
            raw = [x + "%" for x in raw[:-1]] + raw[-1:]
        numbers = [_number(x) for x in raw]
        if prior:
            if sum(map(Fraction, numbers)) == 1 and all(Fraction(n) >= 0 for n in numbers):
                put("prior", numbers)
            else:
                ask("What probabilities sum to one in the order of the possible types?")
        elif (
            re.search(
                r"\b(?:types?|values?|valuations?|worth|costs?|bids?|quotes?|reports?|"
                r"beliefs?|confidence|forecasts?|probabilit(?:y|ies)|chances?|estimates?|"
                r"claims?|prices?|grid|drawn|either|finish|complete|predicts?|prediction|do (?:a|the) (?:work|job|task))\b[^,\d]*$",
                before,
            )
            or re.match(r"(?:chance|probability|likely|sure|confidence|in value|in cost)\b", after)
            or kind == "forecast"
            and "%" in match[0]
        ):
            if re.search(r"\b(?:pays?|paid|fee|receives?|earns?|price of|deposit)\b[^,\d]*$", before):
                ask("How do the payments vary with each report and outcome?")
            elif len(set(numbers)) != len(numbers):
                ask("Which distinct values can be reported?")
            elif kind == "forecast" and not all(0 <= Fraction(n) <= 1 for n in numbers):
                ask("Which probabilities between zero and one can the forecaster report?")
            else:
                put("types", numbers)

    for pattern, key in [
        (rf"\b{_ENTRY} (?:fee|costs?|charge)(?: is| of)?[:= ]+({_N})", "entry"),
        (rf"\b(?:each|everyone|both|all|(?:each|every) {_ACTOR}) pays? ({_N})", "entry"),
        (
            rf"\b{_OUTSIDE}(?: is worth| is| gives| pays| earns| of| for(?: a)?(?: guaranteed)?(?: payoff of)?| yields)?[:= ]+({_N})",
            "outside",
        ),
        (rf"({_N}){_JOINS}", "entry"),
        (rf"({_N}){_LEAVES}", "outside"),
    ]:
        for m in re.finditer(pattern, s):
            put(key, _number(m[1]))


def _payment(s, kind, put, ask):
    s = re.sub(r"\b(?:not|instead of|rather than) (?:the )?(?:first|second) price\b", "", s)
    if kind == "forecast":
        if re.search(r"\b(?:brier|quadratic|1 minus (?:the )?squared error)", s):
            put("payment", "brier")
        if re.search(
            r"\b(?:linear|1 minus (?:the )?absolute error)|"
            r"probability [^.]*?(?:actual|realiz|observed|happens|comes true)",
            s,
        ):
            put("payment", "linear")
        if re.search(
            r"\b(?:gets?|pays?|paid|earns?|score[sd]?|reward[sd]?) (?:for |by |is |equals? )?"
            r"(?:(?:the|its|their|reported|stated|claimed) )*confidence|"
            r"(?:stated|reported|claimed) probability (?:regardless|independent|whether)",
            s,
        ):
            put("payment", "confidence")
        return

    if re.search(
        r"\b(?:second price|vickrey|runner up(?:'s)?(?: bid| quote| price)|"
        r"second (?:high(?:er|est)?|low(?:er|est)?) (?:bid|quote|report|offer|cost|price)s?)\b|"
        r"(?:pay\w*|paid|receives?|gets?) (?:at )?(?:the )?(?:other|next|second|runner up|rival)"
        r"(?: (?:highest|lowest|agent|bidder))?(?:'s)?(?: (?:bid|quote|price|report|amount|offer))?\b",
        s,
    ):
        put("payment", "second")
    if re.search(
        rf"\ball pay (?:auction|contest|rule)\b|\b(?:both|all|each|everyone|(?:all|each|every) {_ACTOR}) "
        rf"(?:pays?|receives?) (?:their|its|his|her) (?:own )?{_BID}\b",
        s,
    ):
        put("payment", "all")
    elif re.search(
        rf"\b(?:first price|pay as (?:you )?bid|pay what (?:you|they) bid|as bid)\b|"
        rf"(?:pays?|paid|receives?|gets?|earns?|charged|collects?) (?:exactly |at )?"
        rf"(?:(?:their|its|the|my|your|his|her|own|winning|reported|winner's) )+{_BID}\b|"
        r"(?:pays?|paid|receives?) (?:exactly )?what (?:they|it) (?:bid|quoted|asked|reported)",
        s,
    ):
        put("payment", "own")

    if re.search(
        r"\b(?:no (?:other )?(?:payments?|money|transfers?|charges?|fees?|price)"
        r"\b(?! (?:otherwise|beyond|for entering|to enter))|nothing is paid|"
        r"without pay(?:ing|ment)|for free|(?:nobody|neither|no ?one) (?:pays|is paid)|"
        r"(?:payments|transfers|charges) are (?:0\b(?![./]\d)|not allowed)|"
        r"(?:wins?|winner|winning [a-z]+) (?:and )?pays (?:nothing|0\b(?![./]\d)))",
        s,
    ):
        put("payment", "free")
    for m in re.finditer(
        rf"\b(pays?|paid|receives?|earns?|gets?|charged|prize|reward|fee)"
        rf" (?:(?:a|flat|fixed|payment|fee|amount|of|is|exactly) )*({_N})(?![\w%])",
        s,
    ):
        before, after = s[: m.start()], s[m.end() :]
        if (
            re.search(
                rf"\b(?:both|everyone|all|every {_ACTOR}|each(?: {_ACTOR})?|{_ENTRY}|{_OUTSIDE}) $", before
            )
            or re.match(_JOINS, after)
            or re.match(_LEAVES, after)
            or re.match(r" (?:jobs?|items?|seats?|tasks?|slots?|contracts?|units? of)\b", after)
        ):
            continue
        if m[2].endswith("%"):
            ask("What is the exact charge or reward for each possible report?")
            continue
        if re.search(r"\blos(?:er|ers|ing [a-z]+) $", before):
            if _number(m[2]) != "0":
                ask("How much does losing cost relative to winning and leaving?")
            continue
        if _number(m[2]) == "0":
            put("payment", "free")
            continue
        receives = m[1] not in ("pays", "pay", "charged", "fee") or before.endswith("fixed ")
        if kind == "cost" and not receives:
            ask("Does the worker pay a fee or receive money for doing the work?")
        else:
            put("payment", "reward" if receives and kind == "value" else "fixed")
            put("amount", _number(m[2]))


def _information(s, spec, put, ask):
    # A single probability determines the prior only with two possible types.
    types = spec.get("types", [])
    if spec.get("payment") in ("base", "flat", "shifted"):
        types = types[1:]  # zero represents withdrawal
    target = rf"(high|low|{_N})"
    patterns = [
        rf"\b(?:rival|opponent|other {_ACTOR}) (?:is |worth |bids? |reports? |submits? |has value )*"
        rf"{target} (?:with (?:probability|chance) )?({_N})",
        rf"\b(high|low)(?: (?:type|value|cost|bid))? (?:is |occurs? |happens? |has )+(?:with probability )?({_N})",
        rf"({_N}) (?:chance|probability|likelihood) (?:of |that )(?:(?:the|a|rival|opponent|other|bidder|being|is|has|worth|value|cost|type|bids?|reports?) )*{target}\b",
        rf"\b(?:value|cost|type|report|bid) {target} (?:occurs? |is |has )*(?:with probability )?({_N})",
    ]
    for j, pattern in enumerate(patterns):
        for m in re.finditer(pattern, s):
            t, prob = (m[2], m[1]) if j == 2 else (m[1], m[2])
            if t in ("high", "low") and types:
                t = (max if t == "high" else min)(types, key=Fraction)
            elif t not in ("high", "low"):
                t = _number(t)
            probability = Fraction(_number(prob))
            if len(types) == 2 and t in types and 0 <= probability <= 1:
                put("prior", [str(probability if x == t else 1 - probability) for x in types])
            else:
                ask("What is the probability of each possible rival report?")

    seen = re.search(
        rf"\b(?:sees?|seeing|learns?|observe[sd]?|knows?|shown) "
        rf"(?:(?:the|each|every|all|their) )*(?:other|rival|opponent|bids?|quotes?|reports?)|"
        rf"\b(?:open|public|visible|revealed) {_BID}\b|"
        rf"\b{_BID} (?:(?:are|is|made|always) )*(?:shown|revealed|visible|public|known)\b",
        s,
    )
    hidden = re.search(
        r"\b(?:hidden|blind|sealed|secret(?:ly)?|simultaneous(?:ly)?|unseen|private bids?|"
        r"(?:cannot|can't|don't|never|doesn't|do not|does not) (?:see|observe|know)|"
        r"no ?one sees|before seeing|"
        r"without (?:seeing|knowing)|not visible|(?:only |visible |revealed )after "
        r"(?:the )?(?:bid|report)\w*|after (?:they |both |each )?(?:submit|choos|decid|commit|plac|mak|send|giv)\w*|"
        r"(?:bids?|reports?|quotes?) (?:are |is )?(?:not |never )?(?:disclosed|revealed) until)\b",
        s,
    )
    if (
        hidden
        and re.search(r"\b\w+ (?:sees|observes|knows|learns) \w+'s (?:bid|quote|report)", s)
        and not re.search(r"\bafter\b", s)
    ):
        ask("What information does each participant have at the time of the decision?")
    if re.search(r"\b(?:signal|hint|clue|noisy|tip)\b", s) and not re.search(r"\bno (?:signal|clue|hint)", s):
        put("info", "signal")
        m = re.search(rf"({_N}) (?:accurate|correct|reliable|right|accuracy|of the time)", s)
        if not m:
            m = re.search(
                rf"\b(?:accuracy|right|correct|reliable|accurate|clue|signal)"
                rf"(?: of| is| with probability| with chance)? (?:the time )?({_N})",
                s,
            )
        if m:
            put("accuracy", _number(m[1]))
        else:
            ask("How often does the clue correctly identify each rival report?")
    elif hidden or re.search(r"\bno (?:signal|clue|hint)\b", s):
        put("info", "hidden")
    elif seen and not re.search(r"(?:chance|probability) of (?:seeing|observing)|sometimes see", s):
        put("info", "seen")


def _challenge(s, spec, put, ask, notes):
    """Each explicit X → Y is permission for X to challenge the current holder Y."""
    if not re.search(r"\b(?:challenge[sd]?|dethrone[sd]?|unseat[sd]?)\b|→|->", s):
        return False
    from .market import digits

    names = spec.get("names") or [digits(i) for i in range(spec.get("count", 0))]
    if not names:
        ask("Which agents can challenge which holders?")
        return True
    lookup = {name.lower(): i for i, name in enumerate(names)}
    actor = r"\b(?:" + "|".join(sorted(map(re.escape, lookup), key=len, reverse=True)) + r")\b"
    holds = re.search(
        f"({actor})"
        + r" (?:currently )?(?:holds? (?:the |a |1 )?(?:seat|position|office)|is (?:the )?(?:holder|incumbent|leader))\b",
        s,
    )
    if not holds:
        holds = re.search(r"\b(?:holder|incumbent|leader) (?:is )?(" + actor + ")", s)
    if holds:
        put("holder", lookup[holds[1]])
    else:
        ask("Who holds the seat before this challenge?")

    # Read each verb or arrow separately, so a chain uses its middle names twice.
    group = actor + rf"(?:(?:,\s*(?:and )?| and | & ){actor})*"
    anyone = rf"(?:anyone|everyone|everybody|all(?: {_ACTOR})?|every {_ACTOR})(?: else)?"
    party = rf"(?:{anyone}|(?:the )?(?:holder|leader|incumbent)|nobody|no one|{group})"
    verb = r"(?:challenges?|dethrones?|unseats?)"

    def ids(words):
        if re.fullmatch(anyone, words):
            return range(len(names))
        if re.fullmatch(r"(?:the )?(?:holder|leader|incumbent)", words):
            return [spec["holder"]] if "holder" in spec else []
        return [lookup[x] for x in re.findall(actor, words)]

    edges = set()
    right_end = 0
    for match in re.finditer(rf"\b{verb}\b|→|->", s):
        # A previous target is a new subject only in an adjacent arrow chain.
        before = s[right_end : match.start()].strip()
        if not before and match[0] in ("→", "->"):
            before = s[: match.start()].strip()
        after = s[match.end() :].lstrip()
        before = re.sub(r" (?:can|may|(?:is|are) allowed to)$", "", before)
        if re.search(r"\b(?:cannot|never|can't|may not|not allowed to)$", before):
            ask("Which challenges are allowed? List them as B → A if B can challenge A.")
            continue
        start = len(s) - len(after)
        after = re.split(rf"(?:,\s*| and )(?={actor}\s*(?:(?:can |may )?{verb}\b|→|->))", after, maxsplit=1)[
            0
        ]
        left, right = re.search(rf"\b({party})$", before), re.match(rf"({party})\b", after)
        if not left or not right or re.match(r"^(?:,? (?:or|and|except|but) |, ?\w)", after[right.end() :]):
            ask("List each allowed challenge, for example B → A if B can challenge A.")
            continue
        right_end = start + right.end()
        edges.update((i, j) for i in ids(left[1]) for j in ids(right[1]) if i != j)
    put("edges", [list(x) for x in sorted(edges)])
    put("allocation", "challenge")
    if re.search(
        r"\b(?:holder|incumbent|leader) (?:keeps? (?:the )?seat (?:on |in )?|wins? )ties?\b|ties? (?:favor|go to) (?:the )?(?:incumbent|holder)",
        s,
    ):
        put("tie", "holder")
    elif re.search(r"\bties?\b[^.;!?]*\b(?:random\w*|fair\w*|equally)\b", s):
        put("tie", "fair")
    elif re.search(r"\bties? (?:favor|go to) (?:the )?first\b", s):
        put("tie", "first")
    elif "tie" in s:
        ask("Who has priority when the holder and a challenger tie?")
    if not re.search(
        r"\b(?:higher|highest|largest|top) (?:eligible |allowed )?(?:bid|report|value|wins?)", s
    ):
        ask("Does the highest eligible bid take the seat, or is there a different test?")
    notes.append(
        "One seat and one round. Unlisted challenges are unavailable. The value comparison includes everyone."
    )
    return True


def _assignment(s, spec, put, ask, notes):
    # Keep a runner-up price out of the allocation decision.
    ranking = re.sub(r"\b(?:second|next) (?:highest|lowest|higher|lower)\b", "", s)
    for pattern, allocation in [
        (r"high(?:er|est)?|largest|biggest|top|maximum|most", "highest"),
        (r"low(?:er|est)?|smallest|cheapest|minimum|least", "lowest"),
    ]:
        if re.search(
            rf"\b(?:{pattern}) (?:reported |stated |quoted )?"
            rf"(?:{_BID}|bidder|wins?|gets?|takes?|score|number)\b",
            ranking,
        ):
            put("allocation", allocation)
    if re.search(
        rf"\b(?:first {_ACTOR}|incumbent|leader) (?:always |automatically )?"
        rf"(?:wins?|gets? (?:the )?(?:task|job|work))(?! (?:if |in (?:a |the )?|on )?tie)\b",
        s,
    ):
        put("allocation", "first")
        if "incumbent" in s:
            notes.append("The first agent is the incumbent.")
    if "allocation" not in spec and re.search(
        r"\b(?:first price|second price|vickrey|reverse)(?: sealed bid)? auction", s
    ):
        put("allocation", "lowest" if spec.get("kind") == "cost" else "highest")
    ties = r"[^.;!?]*"
    fair = r"(?:fair\w*|random\w*|equally(?! likely)|coin|evenly|split|lottery|50/50|50%)"
    if re.search(rf"\b{_TIE}{ties}\b{fair}|\b{fair}{ties}\b{_TIE}\b", s):
        put("tie", "fair")
    if re.search(
        rf"\b{_TIE}{ties}\b(?:first(?! price)|incumbent)|"
        rf"\b(?:first {_ACTOR}|incumbent){ties}\b{_TIE}\b",
        s,
    ):
        put("tie", "first")
    names = spec.get("names", ["A", "B"])
    for name in names:
        who = rf"\b{re.escape(name.lower())}\b"
        if re.search(
            rf"ties? (?:go(?:es)?|going) to (?:the |{_ACTOR} )?{who}|"
            rf"{who} (?:wins?|takes?) ties|(?:if tied|on ties),? {who} wins",
            s,
        ):
            if name == names[0]:
                put("tie", "first")
            else:
                ask(f"Should {name} have first priority in every tie?")
                return
    if "tie" not in spec and re.search(r"\b(?:ties?|tied|tie break)\b", s):
        ask("Who wins a tie? Is it an equal draw or is there a priority order?")


def _scope(s, ask):
    s = re.sub(r"\b(?:no |without (?:a )?)(?:reserve|fees?|budget|deposit|collateral|threshold)\b", "", s)
    for pattern, question in [
        (
            r"(?:next|each|every|multi) (?:round|auction|contest|turn|challenge)|future|repeated|rounds|permanent|reputation|participate later",
            "What is the value now of future control, work or challenges after each choice?",
        ),
        (
            r"neighbou?rs?|topolog\w*|tournaments?|pairwise|bracket|network|only \w+ (?:can|may) (?:bid|compete)",
            "Which participants compete in this decision, and how does the result affect the others?",
        ),
        (
            r"budget|deposit|collateral|stake[sd]?|limited liability",
            "Which reports or payments become unavailable because of funds at risk?",
        ),
        (
            r"collu\w*|coalition\w*|side payments?|joint deviation|brib\w*|"
            r"(?:shared|share (?:a|the|one|1)) (?:goal|reward|objective)",
            "Who can act together and whose payoff guides the choice?",
        ),
        (
            r"reserve|threshold|minimum bid|cap on|only if|except when|unless|whenever|depends? on whether|"
            r"(?:if|when) (?:the )?(?:(?:highest|lowest|winning|losing|their|your|its|my) )?(?:bid|quote|report|winner|loser|agent)\b|"
            r"(?:if|when) (?:it |they )?(?:fails?|succeeds?)",
            "What is the outcome and payment on each side of that condition?",
        ),
        (
            r"(?:chance|probability) of (?:seeing|observing)|sometimes see\w*|partial information",
            "When do agents learn a rival's report, and what remains hidden?",
        ),
        (
            r"(?:bid|quote|report|amount|price|points?) (?:plus|minus|times|multiplied|reduced|increased)|"
            r"(?:bid|report|quote|price)\s*[+×-]\s*\d|bonus|penalt\w*|refund\w*|surcharge|discount|"
            r"also (?:earn|receiv|lose|pay|get)\w*|standby fee|for showing up|twice (?:the|their|its)|no private value",
            "What is the total payment for winning, losing and leaving, including any extra charges or rewards?",
        ),
        (
            r"any (?:real |positive |whole )?(?:number|amount|bid|value)|continuous(?:ly)?|(?:bid|report|quote) (?:anywhere )?between",
            "Which exact reports should I test? Checking a finite list only covers those choices.",
        ),
        (
            r"effort|try hard|risk averse|risk seeking|nonlinear (?:utility|payoff)|"
            r"(?:guarantee|affect|alter|change|increase|reduce|determine|influence)s? (?:the )?(?:(?:likelihood|probability|chance|odds) of )?(?:winning|success|outcome|event)|"
            r"(?:event|outcome|success|probability|chance) (?:depends on|changes with|is affected by)",
            "How does the choice affect the chance of success or the value of the resulting points?",
        ),
        (
            r"commission|platform cut|percentage fee|% of (?:the |their |its )?(?:bid|report|price)",
            "Which reports set the fee, and who pays it?",
        ),
        (
            r"(?:hide|falsify|forge|fake|manipulate) (?:the )?(?:evidence|proof|identity|result)|"
            r"sybils?|multiple (?:identities|accounts|reports)|verification|audits?",
            "What changes if someone alters evidence or uses more than one report?",
        ),
        (
            r"correlated|dependent types|different (?:priors|distributions)|not independent",
            "How does each person's information change the odds of the rival reports?",
        ),
        (
            r"(?:[2-9]|\d{2,}|multiple) (?:winners?|jobs?|items?|slots?|units? of|tasks?)",
            "How is each available item assigned, and how much is each bundle worth?",
        ),
    ]:
        if re.search(rf"\b(?:{pattern})\b", s):
            ask(question)


def interpret(text: str) -> dict:
    """Return only the fields supported by this reading, with gaps and cautions."""
    spec, questions, notes, conflicts = {}, [], [], set()

    def ask(q):
        if q not in questions:
            questions.append(q)

    def put(key, value):
        if key in conflicts:
            return
        if example and key == "types" and value == ["1", "2"]:
            value = ["0", *value]  # The book also permits withdrawal.
        if example and key == "prior" and len(value) == 2:
            value = ["0", *value]
        if key in spec and spec[key] != value:
            conflicts.add(key)
            spec.pop(key)
            ask(f"I found more than one reading for {key}. Which one applies?")
        else:
            spec[key] = value

    s = _normal(text)
    example = re.search(r"\b(?:example|ex\.?) *#?13\b", s)
    if names := _names(text):
        put("names", names)
        put("count", len(names))
    for count in re.findall(rf"\b(\d+) (?:competing |independent |ai )*{_ACTOR}\b", s):
        put("count", int(count))
    if "count" not in spec and re.search(rf"\b(?:both|a pair of) {_ACTOR}\b", s):
        put("count", 2)

    forecast = re.search(
        r"\b(?:brier|forecast\w*|(?:probability|chances?) of (?:success|succe\w*|finish\w*)|"
        r"private probabilit(?:y|ies)|reported probability|confidence|"
        r"likely to succeed|squared error|beliefs?)\b",
        s,
    )
    cost = re.search(
        r"\b(?:costs?|procurement|reverse auction|suppliers?|contractors?|expenses?|"
        r"(?:finish|complete|do) (?:a|the) (?:work|task|job) for)\b",
        re.sub(rf"\b(?:{_ENTRY}|winning|participating|entering|it) costs?\b", "", s),
    )
    value = re.search(r"\b(?:values?|valuations?|worth|willing to pay|buyers?)\b", s)
    if example:
        spec.update(kind="value", allocation="highest", tie="fair", types=["0", "1", "2"])
        put("count", 2)
        for bill in ("base", "shifted", "flat"):
            if re.search(rf"\b{bill}\b", s):
                put("payment", bill)
        if "payment" not in spec:
            ask("Example 13 gives average bills. Should I use the base, shifted or flat bills?")
        notes.append("The collection rules extend Example 13. Reporting zero withdraws.")
    elif forecast:
        put("kind", "forecast")
        put("allocation", "score")
        if re.search(rf"\b(?:a|single|one) {_ACTOR}\b", s) and "count" not in spec:
            put("count", 1)
        if spec.get("count", 1) != 1:
            ask("Can each forecast be scored separately without affecting a rival's result?")
        if re.search(
            r"\b(?:wins?|winner|compete|award\w*|gets? (?:all |the )*(?:capital|work|task|job))\b", s
        ):
            ask(
                "A forecast alone gives no value for winning. What does the bot gain or lose by getting the work?"
            )
    elif cost or value or re.search(r"\b(?:bidders?|auction|prize|willingness to pay|bid for)\b", s):
        put("kind", "cost" if cost else "value")
    else:
        ask("Are people reporting the value of winning, a cost of doing work or a probability?")

    if not example and not forecast and not _challenge(s, spec, put, ask, notes):
        _assignment(s, spec, put, ask, notes)

    try:
        _numbers(s, spec.get("kind"), put, ask)
        if not example:
            _payment(s, spec.get("kind"), put, ask)
        if not forecast:
            _information(s, spec, put, ask)
    except (ValueError, ZeroDivisionError, OverflowError):
        ask("Which numbers are exact? Check the fractions and probabilities.")

    if not forecast and "types" in spec and "prior" not in spec and "prior" not in conflicts:
        if (
            re.search(
                r"\b(?:not equally|more|less|as|unequally) likely|non ?uniform|not uniform|"
                r"(?<!clue )(?<!signal )(?<!hint )with probabilit(?:y|ies)\b",
                s,
            )
            and spec.get("info") != "signal"
        ):
            ask("What probability should I use for each possible rival report?")
        elif example:
            put("prior", ["0", "1/2", "1/2"])
        elif re.search(r"\b(?:equally likely|uniform(?:ly)?|equiprobable)\b", s):
            put("prior", [f"1/{len(spec['types'])}"] * len(spec["types"]))
    if "prior" in spec and "types" in spec and len(spec["prior"]) != len(spec["types"]):
        ask("What is the probability of each private type in the order listed?")
    if spec.get("info") == "signal":
        support = (
            sum(Fraction(w) > 0 for w in spec["prior"]) if "prior" in spec else len(spec.get("types", []))
        )
        if "types" in spec and support < 2:
            ask("What other rival report can the clue refer to?")
        if support > 2:
            notes.append("I spread wrong clues evenly across other possible reports.")
        if spec.get("count", 2) > 2:
            notes.append("Each agent gets one clue about the first other participant in the list.")
        if "accuracy" in spec and not 0 <= Fraction(spec["accuracy"]) <= 1:
            ask("How accurate is the clue as a percentage or a probability between zero and one?")
    if spec.get("payment") == "second" and (spec.get("count") == 1 or spec.get("allocation") == "first"):
        ask("Who sets the runner-up price if there is no ranking of two or more bids?")
    if spec.get("payment") in ("own", "all", "second"):
        transfer = r"\b(?:pays|pay) " if cost else r"\b(?:receives?|is paid|are paid) "
        if re.search(transfer + rf"(?:(?:the|own|their|its|second|lowest|highest) )+{_BID}\b", s):
            ask("Who pays whom when the chosen bid sets the price?")
    if spec.get("payment") not in ("fixed", "reward"):
        spec.pop("amount", None)
    if spec.get("payment") == "brier" and "brier" in s:
        notes.append("I read Brier scoring as earning one minus squared error for a binary event.")
    if "count" not in spec and "count" not in conflicts:
        ask("How many decision makers are there?")
    if "types" not in spec and "types" not in conflicts:
        ask("Which exact private values, costs or beliefs are possible and can be reported?")
    if "allocation" not in spec and "allocation" not in conflicts:
        ask("How do the reports decide who gets the item or work?")
    if "payment" not in spec and "payment" not in conflicts and not example:
        ask("How does each person's payment or score depend on the reports and outcome?")

    _scope(s, ask)
    return {"spec": spec, "questions": questions, "notes": notes}
