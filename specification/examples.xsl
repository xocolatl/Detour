<?xml version="1.0" encoding="UTF-8"?>
<!--
  Turns the specification into a plain-text manifest of what in it can be compared with the
  implementation. The compiler's tests read it (compiler/cli/tests/specification.rs) and check
  that the implementation does what the specification says. It applies to detour.xml with
  XInclude processing, as the specification's build does.

  The manifest is a series of records, each starting with a line that begins with "@@ ":

    @@ example <id> <number>   an example, where <id> is its section's or chapter's, and
                               <number> counts the examples in the whole specification;
                               "kind", "valid", "exit", "given", "input", and "output" lines
                               follow, from its attributes (see schema.rng), with each line
                               break in "input" and "output" written as \n and each backslash
                               as \\
    @@ text                    the example's text, up to the next record
    @@ symbols                 the terminals of the `symbol` production, one on each line
    @@ keywords                the words the Keywords section lists, one on each line
    @@ terminals               the terminals of every production made of tokens rather than
                               characters, one on each line, which may repeat
    @@ end                     the end of the manifest
-->
<xsl:stylesheet version="1.0" xmlns:xsl="http://www.w3.org/1999/XSL/Transform">
  <xsl:output method="text" encoding="UTF-8"/>

  <xsl:template match="/">
    <xsl:apply-templates select="//example"/>

    <xsl:text>@@ symbols&#10;</xsl:text>
    <xsl:for-each select="//production[@name = 'symbol']/t">
      <xsl:value-of select="."/>
      <xsl:text>&#10;</xsl:text>
    </xsl:for-each>

    <xsl:text>@@ keywords&#10;</xsl:text>
    <xsl:for-each select="//section[@id = 'keywords']/p[1]/code">
      <xsl:value-of select="."/>
      <xsl:text>&#10;</xsl:text>
    </xsl:for-each>

    <!-- The lexical chapter's productions are made of characters, as in exponents and escapes. -->
    <xsl:text>@@ terminals&#10;</xsl:text>
    <xsl:for-each select="//chapter[@id != 'lexical']//production/t">
      <xsl:value-of select="."/>
      <xsl:text>&#10;</xsl:text>
    </xsl:for-each>

    <xsl:text>@@ end&#10;</xsl:text>
  </xsl:template>

  <xsl:template match="example">
    <xsl:text>@@ example </xsl:text>
    <xsl:value-of select="ancestor::*[self::section or self::chapter][1]/@id"/>
    <xsl:text> </xsl:text>
    <xsl:number level="any"/>

    <xsl:text>&#10;kind </xsl:text>
    <xsl:value-of select="@kind"/>
    <xsl:text>&#10;valid </xsl:text>
    <xsl:choose>
      <xsl:when test="@valid = 'no'">no</xsl:when>
      <xsl:otherwise>yes</xsl:otherwise>
    </xsl:choose>
    <xsl:if test="@exit">
      <xsl:text>&#10;exit </xsl:text>
      <xsl:value-of select="@exit"/>
    </xsl:if>
    <xsl:if test="@given">
      <xsl:text>&#10;given </xsl:text>
      <xsl:value-of select="@given"/>
    </xsl:if>
    <xsl:if test="@input">
      <xsl:text>&#10;input </xsl:text>
      <xsl:call-template name="escape">
        <xsl:with-param name="text" select="@input"/>
      </xsl:call-template>
    </xsl:if>
    <xsl:if test="@output">
      <xsl:text>&#10;output </xsl:text>
      <xsl:call-template name="escape">
        <xsl:with-param name="text" select="@output"/>
      </xsl:call-template>
    </xsl:if>

    <xsl:text>&#10;@@ text&#10;</xsl:text>
    <xsl:value-of select="."/>
    <xsl:text>&#10;</xsl:text>
  </xsl:template>

  <!-- `text` on one line: each backslash doubled, and each line break written as \n. -->
  <xsl:template name="escape">
    <xsl:param name="text"/>
    <xsl:variable name="first" select="substring($text, 1, 1)"/>
    <xsl:if test="$text != ''">
      <xsl:choose>
        <xsl:when test="$first = '\'">\\</xsl:when>
        <xsl:when test="$first = '&#10;'">\n</xsl:when>
        <xsl:otherwise>
          <xsl:value-of select="$first"/>
        </xsl:otherwise>
      </xsl:choose>
      <xsl:call-template name="escape">
        <xsl:with-param name="text" select="substring($text, 2)"/>
      </xsl:call-template>
    </xsl:if>
  </xsl:template>
</xsl:stylesheet>
